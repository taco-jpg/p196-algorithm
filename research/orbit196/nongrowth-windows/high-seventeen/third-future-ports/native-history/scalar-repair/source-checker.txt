import hashlib,json,re
from pathlib import Path

BASE=Path('/workspace/scratch/p196-manager365-native-recovery')
R=BASE/'repair-three-growing-nine26-295'
OUT=Path(__file__).resolve().parent
def ident(s):
    b=s.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
old=(R/'ORIGINAL_SOURCE.lean').read_text()
new=(R/'SELECTED_SOURCE.lean').read_text()
audit=(R/'IMPORTED_AUDIT.lean').read_text()
delta=json.loads((R/'EXACT_FORWARD_INVERSE.json').read_text())
checks=[]
def check(name,value):
    checks.append({'name':name,'pass':bool(value)})
    assert value,name
check('original source identity',ident(old)['git_blob']=='feaef353b09b07877711520d4b27d54a990f86fe')
check('selected source identity',ident(new)['git_blob']=='473db49da1ad5141fe19de491722a8e9ba62d7ea')
check('unchanged full audit identity',ident(audit)['git_blob']=='eae7201cd7ddd54f5493890387b9ec1b7471dda1')
name='three_growing_nine_small_following'
marker='theorem '+name+'\n'
def header(s): return s[s.index(marker):s.index(' := by',s.index(marker))]
oh,nh=header(old),header(new)
check('complete public header literal',oh==nh)
check('original prefix including three helper bodies literal',old[:old.index(marker)]==new[:new.index('/- The new arithmetic helpers')])
check('only two declared edit regions',len(delta['edits'])==2)
e0,e1=delta['edits']
check('helper insertion anchor unique',old.count(e0['anchor_before'])==1 and e0['before']=='')
forward=old.replace(e0['anchor_before'],e0['after']+e0['anchor_before'],1)
check('old public proof unique',forward.count(e1['before'])==1)
forward=forward.replace(e1['before'],e1['after'],1)
check('full forward literal reconstruction',forward==new)
back=new.replace(e1['after'],e1['before'],1).replace(e0['after'],'',1)
check('full inverse literal reconstruction',back==old)
check('nine new private scalar/index helpers',len(re.findall(r'^private theorem scalar_',new,re.M))==9)
body=new[new.index(' := by',new.index(marker))+len(' := by'):new.index('#print axioms',new.index(marker))]
check('public proof has no omega',not re.search(r'\bomega\b',body))
check('all nine column facts retained',len(re.findall(r':= column_constraints ',body))==9)
check('all six growing balance equations retained',len(re.findall(r':= growing_balance ',body))==6)
check('source sole Foundation import',re.findall(r'^import (.+)$',new,re.M)==['P196.Foundations.LychrelDigitSums'])
check('options preserved',re.findall(r'^set_option .+$',old,re.M)==re.findall(r'^set_option .+$',new,re.M))
check('no bypass declarations',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',new))
check('one exact axioms query',re.findall(r'^#print axioms (.+)$',new,re.M)==[name])
ah=audit[audit.index('example')+len('example'):audit.index(' := by')]
ph=nh[len('theorem '+name):]
norm=lambda s:re.sub(r'\s+','',s)
check('audit complete signature equals theorem',norm(ah)==norm(ph))
args='f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall'.split()
call=re.search(r'^  exact (.+)$',audit,re.M).group(1).split()
check('full26 audit argument order',len(args)==26 and call==['P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.'+name]+args)
check('all three correlated branches retained',all(x in nh for x in ['(f (i+1)=0 →','(f (i+1)=1 →','(f (i+1)=9 →']))
old_result=json.loads((R/'ORIGINAL_FAILED_RESULT.json').read_text())
packet={'schema':'p196.manager365.full26.independent-source-review.v1','status':'SOURCE_REVIEW_PASS_NATIVE_NOT_RUN','source':ident(new),'original':ident(old),'audit':ident(audit),'checks':checks,'check_count':len(checks),'public_arguments':26,'native_calls':0,'source_bodies':{'old':old,'selected':new,'audit':audit},'delta':delta,'old_result':old_result,'mathematical_scope':['Three SAME growing maps at adjacent columns with all original26 point inputs; no selected replacement row or clock.','Current cases are a_i=9,e_i=10 with reflected F/A/E cuts0/1/1, or a_i=10,e_i=1 with reflected cuts1/1/0.','Following source coordinate is0,1,or9 with the full original correlated A/E/D/back conclusions.','Small scalar/index helpers replace large arithmetic contexts; semantic correctness remains subject to strict compilation, kernel replay and full audit.'],'prior_failure':{'actual_result':'d33f42f2a2a49781e59f8bbaabf4606955af9090','independent_review':'810a0153d4a095383610a8e62376aaf8a38710de','active_seconds':179.83499757299978,'cleanup_seconds':0.016326891998687643,'internal_stalled_declaration':'UNKNOWN','retained_charge':True},'decision':'Allow one changed-proof180-active/5-cleanup native scope with30 replay cap; old scope remains exhausted and charged. No unchanged-source retry and no whole P196 closure.'}
raw=json.dumps(packet,indent=2,ensure_ascii=False)+'\n'
(OUT/'COMPLETE_SOURCE_REVIEW.json').write_text(raw)
print(json.dumps({'checks':len(checks),'identity':ident(raw),'status':packet['status']}))
