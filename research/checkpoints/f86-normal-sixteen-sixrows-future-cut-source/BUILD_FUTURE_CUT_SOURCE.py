from pathlib import Path
import re,json,hashlib

root=Path(__file__).resolve().parent
parent=Path('/workspace/scratch/cap-normal-sixteen-upper-four-sixteen-exclusion-0001/checked_packet')
row_parent=Path('/workspace/scratch/cap-row39-object-overlay-0001/source/NormalSixteenUpperFourSuccessor.lean')
future_parent=Path('/workspace/scratch/cap-normal-sixteen-five-upper-four-0001/NormalSixteenFiveUpperFour.lean')
global_root=Path('/workspace/scratch/uniform-future-nine-global-cuts-0001')
old=(parent/'NormalSixteenUpperFourSixteenExclusion.lean').read_text()
old_audit=(parent/'NormalSixteenUpperFourSixteenExclusionAudit.lean').read_text()
old_rows=row_parent.read_text();old_future=future_parent.read_text()
module='NormalSixteenSixRowsFutureCut'
endpoint='same_u26_nine_one_nine_six_rows_future_cut'
old_endpoint='same_u26_nine_one_nine_upper_four_excludes_sixteen'

def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def decl(s,name):
 m=re.search(r'(?m)^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s);assert m,name
 n=re.search(r'(?m)^(?:private )?(?:theorem|def) |^#print axioms ',s[m.end():]);assert n,name
 return s[m.start():m.end()+n.start()]

prefix=old[:old.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenUpperFourTenExclusion','import NormalSixteenUpperFourSixteenExclusion\nimport FutureNineGlobalCuts',1)
prefix=prefix.replace('namespace P196.Research.NormalSixteenUpperFourSixteenExclusion','namespace P196.Research.'+module,1)
prefix+='open P196.Research.NormalSixteenUpperFourSixteenExclusion\n\n'
copies=[]
for name in ['row_bit','row_high','row_low','row_ng','row_grow']:
 copies.append({'name':name,'supplier':fp(old),'text':decl(old,name),'pin':fp(decl(old,name))})
for name,s in [('bit_cases',old),('nine_cut_scalar',old_future),('four_selected_row',old_rows)]:
 copies.append({'name':name,'supplier':fp(s),'text':decl(s,name),'pin':fp(decl(s,name))})
helpers=(root/'NEW_FUTURE_CUT_PROOFS.lean.txt').read_text()
a=old.index('theorem '+old_endpoint);b=old.index(':= by',a);header=old[a:b];colon=header.index(' :\n')
binders=header[:colon].replace(old_endpoint,endpoint,1);parent_result=header[colon+3:]
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine'
assert len(args.split())==51
appendix='''Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 → Q U L 39 = 9 →
      carry (nextColumns (Q U L) L) ((L + 1) - 40) = 0 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 39 = 9 ∧
      carry (nextColumns (Q U L) L) 40 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 40 =
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 ∧
      (carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 39 = 0 →
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 40) = 1)'''
proof='''  have current := same_u26_nine_one_nine_upper_four_excludes_sixteen
    '''+args+'''
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355 u374 q399
  have ten := current.1
  have earlier := ten.1.1
  obtain ⟨_u3618,_t3617,_r3614,_q369,_p369,_match36,_v38,_l40,_pl370,_ph361,_ph371,
    _ul371,_tl371,_rl371,_uh370,_th370,_rh370,_ql360,ql370,_b36,_bl361,_cl360,_bh361,_ch361,_oldFrame⟩ :=
    earlier.1.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355
  have rows37 := (earlier.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355).1
  have q379 := (four_selected_row _ _ _ _ _ _ _ rows37 u374).2.2.1
  have q389 : Q U L 38 = 9 :=
    (((earlier.2 q30nine u31nine q32eighteen u33twelve q3418 q355).2 u374).2.2.2.2.1)
  obtain ⟨_rows39,_valuesU,_valuesP,_ul390,_tl391,_rl391,_nine,_other,_v41,l43,bl391,future39⟩ :=
    ten.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  obtain ⟨qh391,b399,_oldConditionalFrame⟩ := future39 q399
  clear current ten earlier rows37 future39 _oldFrame _oldConditionalFrame
  have ql380 : carry (Q U L) 38 = 0 := by rw [row_low (Q U L) 37,q379,ql370]
  have ql390 : carry (Q U L) 39 = 0 := by rw [row_low (Q U L) 38,q389,ql380]
  have frame39 : Frame (Q U L) L 39 := ⟨q399,ql390,qh391,b399,bl391⟩
  have room39 : 39 < L := Nat.lt_of_lt_of_le (by decide : 39 < 43) l43
  exact frame_future_cuts (Q U L) L 39 hQ hB room39 hcQ hcB hcC hsmall frame39
'''
names=['frame_terminal_room','frame_reflected_b_zero','frame_future_cuts',endpoint]
source=prefix+''.join(c['text'] for c in copies)+helpers+'\n'+binders+' :\n  (\n'+parent_result+'\n  ) ∧ ('+appendix+') := by\n'+proof
source+='\n'+''.join('#print axioms '+n+'\n' for n in names)+'end P196.Research.'+module+'\n'

a=old_audit.index('theorem literal_'+old_endpoint);b=old_audit.index(' :=\n',a);lit=old_audit[a:b];c=lit.index(' :\n')
literal_binders=lit[:c].replace('literal_'+old_endpoint,'literal_'+endpoint,1);literal_parent=lit[c+3:]
audit_prefix=prefix.replace('import NormalSixteenUpperFourSixteenExclusion\nimport FutureNineGlobalCuts','import '+module,1)
audit_prefix=audit_prefix.replace('namespace P196.Research.'+module,'namespace P196.Research.'+module+'Audit',1)
audit_prefix+='open P196.Research.'+module+'\n\n'
generic_args={'frame_terminal_room':'q L i hi hg frame','frame_reflected_b_zero':'q L i hq hB hi hg hB0 hC0 hsmall frame','frame_future_cuts':'q L i hq hB hi hg hB0 hC0 hsmall frame'}
generic=[];gaudit=''
for n,arg in generic_args.items():
 a=helpers.index('theorem '+n);b=helpers.index(':= by',a);h=helpers[a:b]
 expanded=h.replace('theorem '+n,'theorem literal_'+n,1).replace('Frame q L i','(q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧ nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1)')
 gaudit+=expanded+' :=\n  P196.Research.'+module+'.'+n+' '+arg+'\n\n'
 generic.append({'name':n,'arguments':arg.split(),'source_header':h,'literal_header':expanded})
audit=audit_prefix+gaudit+literal_binders+' :\n  (\n'+literal_parent+'\n  ) ∧ ('+appendix+') :=\n  P196.Research.'+module+'.'+endpoint+' '+args+'\n\n'
audit+=''.join('#print axioms literal_'+n+'\n' for n in names)+'end P196.Research.'+module+'Audit\n'

checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
ck('entire checked six-row source conclusion',parent_result in source)
ck('entire expanded checked six-row audit conclusion',literal_parent in audit)
ck('actual51 source telescope exact',binders.replace(endpoint,old_endpoint,1)==header[:colon])
ck('actual51 literal telescope exact',literal_binders.replace('literal_'+endpoint,'literal_'+old_endpoint,1)==lit[:c])
ck('actual51 argument application',source.count(args)==1 and audit.count(args)==1)
ck('no extra actual assumptions',len(args.split())==51)
ck('all generic lowC assumptions unrestricted',all('(frame : Frame q L i)' in x['source_header'] for x in generic))
ck('all generic frame predicates expanded',all('Frame q L i' not in x['literal_header'] for x in generic))
ck('strict room derived from carry growth','frame_terminal_room q L i hi hg frame' in helpers)
ck('uses checked global cut twice',helpers.count('FutureNineGlobalCuts.same_frame_reflected_b_zero')==2)
ck('conditional reflected C qualification retained','39 = 0 →' in appendix)
ck('new full-state invariant not claimed','invariant' not in source)
ck('no placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source))
for x in copies:ck('exact private copy '+x['name'],decl(source,x['name'])==x['text'])
for n,t in [(module+'.lean',source),(module+'Audit.lean',audit)]:
 with (root/n).open('x') as f:f.write(t)
global_publication=json.loads((global_root/'PUBLICATION.json').read_text())
interface={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','module':module,'source':fp(source),'audit':fp(audit),'endpoint':endpoint,'actual51_arguments':args.split(),'generic_interfaces':generic,'parent':{'commit':'c03db0f53e78171be48e0fc12d2c6c5fe12f286f','readback':'c2e008b29edfaebb06d749fc1015265052602de1','source':fp(old),'audit':fp(old_audit)},'parent_source_result_verbatim':parent_result,'parent_expanded_literal_result_verbatim':literal_parent,'appended_conclusion':appendix,'additional_actual_premises':0,'native_executions':0,'object':None,'full_six_state_closure':False,'P196':'UNDECIDED'}
suppliers={'schema':1,'global_cuts':global_publication,'exact_global_source':fp((global_root/'FutureNineGlobalCuts.lean').read_text()),'current_lowC_one_support_source':fp(old_future),'prior_uncompiled_frame_draft':{'commit':'2d0bcbfbf7196bb7c2e042865c8b2cb14003d0e3','readback':'e55cba973db5cf3e4a53c5d166bc3981f403953d','qualification':'Only the five-field definition and elementary terminal-room proof are retained; no prior compilation is claimed.'},'existing_ancestor_closure':{'commit':'3050836f8f7bfec237a2327badfe0d069a08c2d4','scope':'Matched/lower/upper ancestor phase; no duplicate proof.'},'existing_actual_nine_machine':{'commit':'36483b17e037c2153570b6583d1c3e9fdb41c356','scope':'Requires lowC0; not applied to arbitrary lowC.'},'new_result':'Five-field Q9 future frame forces reflected B0 and C_i9, retains lowC unchanged to the next index; reflected C1 is conditional on lowC0. This is not a complete six-row recurrence.'}
for n,v in {'PUBLIC_INTERFACES.json':interface,'EXACT_PRIVATE_COPIES.json':{'schema':1,'count':len(copies),'copies':copies},'SUPPLIER_BINDINGS.json':suppliers,'SOURCE_DATA_REPORT.json':{'schema':1,'status':'PASS_SOURCE_ONLY_DATA','checks':checks,'passed':len(checks),'failed':0,'native_or_old_suite_reruns':0}}.items():
 with (root/n).open('x') as f:f.write(json.dumps(v,indent=2)+'\n')
print(json.dumps({'source':fp(source),'audit':fp(audit),'generic_arguments':[len(x['arguments']) for x in generic],'actual_arguments':51,'exact_private_copies':len(copies),'checks':len(checks),'native':0}))
