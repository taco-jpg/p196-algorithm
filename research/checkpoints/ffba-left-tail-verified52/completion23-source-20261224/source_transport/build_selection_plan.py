"""Bind reviewed source-only targets to the actual Completion22 nonpass set."""
from pathlib import Path
import hashlib,json,re,importlib.util,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent; INP=HERE/'inputs'; OLD=HERE.parent/'completion22_source_preparation/frozen'
P='P196.UniformCapLeftTailDynamics.'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def js(p):return json.loads(Path(p).read_bytes())
lexer_path=HERE.parent/'accepted311_intake_preparation/frozen/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
assert sha(lexer_path.read_bytes())=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
spec=importlib.util.spec_from_file_location('selection23_lexer',lexer_path);lexer=importlib.util.module_from_spec(spec);spec.loader.exec_module(lexer)
def endpoints(path):
 scopes=[];out=[]
 for line in lexer.strip(path.read_text()).splitlines():
  m=re.match(r'^\s*namespace\s+([A-Za-z0-9_.]+)\s*$',line)
  if m:scopes.append(m.group(1));continue
  if re.match(r'^\s*section(?:\s+[A-Za-z0-9_.]+)?\s*$',line):scopes.append(None);continue
  if re.match(r'^\s*end(?:\s+[A-Za-z0-9_.]+)?\s*$',line):assert scopes;scopes.pop();continue
  m=re.match(r'^\s*#print\s+axioms\s+([A-Za-z0-9_.\x27]+)\s*$',line)
  if m:
   n=m.group(1);pre='.'.join(s for s in scopes if s)
   out.append(n if n.startswith('UniformCapLeftTailDynamics.') else pre+'.'+n if pre else n)
 assert not scopes and len(out)==len(set(out))
 return out
def review(path):
 b=path.read_bytes();r=json.loads(b);assert any(str(r.get(k,'')).startswith('PASS') for k in ['verdict','status'])
 return {'path':str(path),'sha256':sha(b)}
def hist(path,rel):return {'path':str(path),'archive_path':rel,'sha256':sha(path.read_bytes())}
old=js(OLD/'manifest.json');oldrows={r['module']:r for r in old['targets']};gate=js(INP/'context/completion22_gate.json')
rootrep=INP/'root94d/completion23-root-repairs-20261224'
repairs={}
for short,pin in [('RootEightPhaseNineSixteenPairs','9a289a6596265d0d8f9c108797190c2b14508818595cae09ab4412814b5063cf'),('RootEightClosingSixEighteenWordWitnesses','5f5ceb7e409c90e7090449e987c7863ea99129faf6544d2d62ea985361fc15c2'),('RootEightClosingSixFirstLowPhaseFiveOne','9f13dcc581aa256b4a0a77b8c11e51dadc3077a45893317512185a9e91712b84')]:
 repairs[P+short]=(rootrep/short/(short+'.lean'),pin,rootrep/'independent_review.json',[hist(rootrep/short/'repair.json','repair.json')],{'commit':'94d5373a4e27381404e397242830c7bcb6143048','prefix':'research/checkpoints/ffba-left-tail-verified52/completion23-root-repairs-20261224'})
repairs[P+'RootEightPhaseFiveTenTenArithmetic']=(INP/'ten_ten_bounded/RootEightPhaseFiveTenTenArithmetic.lean','abe104d92bdc9d1be243e019a3eab6441892426e9c340ee401d072af75e49991',INP/'tail_ee08/ten_ten_bounded/review.json',[hist(INP/'ten_ten_bounded'/n,n) for n in ['repair.json','proof_only.diff']],{'commit':'ee08ce94d91f6dc97f8d7c8639f8ad9da77b5a04','prefix':'research/checkpoints/ffba-left-tail-verified52/completion22-tail-repairs-and-reviews-20261224/ten_ten_bounded','complete_text_container':'complete_source_and_failure_evidence.json'})
repairs[P+'RootEightClosingSixSeventeenSeventh']=(INP/'tail_ee08/seventeen_seventh/RootEightClosingSixSeventeenSeventh.lean.txt','b027fe67598a2a57619297b26ce03f21b080fcca0b87619d6c6f55b4bee042ab',INP/'tail_ee08/seventeen_seventh/independent_review.json',[hist(INP/'tail_ee08/seventeen_seventh'/n,n) for n in ['repair.json','exact_replacements.json']],{'commit':'ee08ce94d91f6dc97f8d7c8639f8ad9da77b5a04','prefix':'research/checkpoints/ffba-left-tail-verified52/completion22-tail-repairs-and-reviews-20261224/seventeen_seventh'})
previous=[]
for record in gate['targets']:
 if record['status']=='PASSED':continue
 module=record['module'];r=oldrows[module]
 if record['status']=='FAILED_NOT_ACCEPTED':
  path,pin,peer,history,origin=repairs[module];assert sha(path.read_bytes())==pin
  previous.append({'module':module,'source_path':str(path),'source_sha256':pin,'reviews':[review(peer)],'history_files':history,'origin':origin})
 else:
  assert record['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS'
  previous.append({'module':module,'source_path':str(OLD/r['source_path']),'source_sha256':r['source_sha256'],'reviews':[],'history_files':[],'origin':r['provenance']})
assert len(previous)==16 and len(repairs)==5
new=[]
def group(folder,names,peer,scope,commit,remote_prefix):
 for short in names:
  path=INP/folder/(short+'.lean');ep=endpoints(path);assert ep
  new.append({'module':P+short,'source_path':str(path),'source_sha256':sha(path.read_bytes()),'endpoints':ep,'reviews':[review(INP/folder/peer)],'scope':scope,'origin':{'commit':commit,'prefix':'research/checkpoints/ffba-left-tail-verified52/'+remote_prefix,'source_file':short+'.lean'}})
root='94d5373a4e27381404e397242830c7bcb6143048'
for folder,names,peer,scope in [
 ('earlier-inlet-source-20261224',['RootEightClosingSixEighteenEarlierInlet'],'review.json','new_same_Q_j18_earlier_inlet'),
 ('earlier-seventh-arithmetic-source-20261224',['RootEightClosingSixEighteenSeventhArithmetic'],'review.json','new_paired_scalar_port_contract'),
 ('six-eighteen-earlier-edges-source-20261224',['RootEightClosingSixEighteenEarlierEdges'],'independent_review.json','new_full_word_phase2_phase3_edges'),
 ('six-eighteen-sixth-edges-source-20261224',['RootEightClosingSixEighteenSixthEdges'],'independent_review.json','new_full_word_phase0_phase1_sixth_edges'),
 ('ten-ten-prefix-source-20261224',['RootEightPhaseFiveTenTenPrefix'],'review.json','new_generic_same_Q_ten_ten_whole_prefix')]:
 group('earlier_five/'+folder,names,peer,scope,root,folder)
for folder,names,scope in [
 ('six-eighteen-seventh-ports-source-20261224',['RootEightClosingSixEighteenSeventhPorts'],'new_same_Q_j18_seventh_ports'),
 ('six-eighteen-whole-prefix-source-20261224',['RootEightClosingSixEighteenPrefixEdges','RootEightClosingSixEighteenWholePrefix'],'new_same_Q_j18_full_prefix_coupling'),
 ('closing-prefix-head-source-20261224',['RootEightClosingPrefixHead'],'new_conditional_word_algebra_head_helper'),
 ('fifth-four-prefix-source-20261224',['RootEightFifthFourPrefixEdges','RootEightFifthFourPrefix'],'new_same_Q_fifth_four_full_prefix_coupling')]:
 group('root94d/'+folder,names,'independent_review.json',scope,root,folder)
group('relay',['RootEightClosingSeventeenRelayEdges','RootEightClosingSeventeenEighteenRelay'],'independent_review/review.json','new_same_Q_j17_eighteen_phase5_phase8_relay','f4e21fed8f7b081e46e89d7010e1d68cbc511e82','closing-seventeen-eighteen-relay-source-20261224')
group('zero_relay',['RootEightClosingSixEighteenRelayEdges','RootEightClosingSixEighteenZeroRelay'],'independent_review.json','new_same_Q_j18_zero_relay','ac6c3f56c966ce816af8b7f7798c5a8f981afaa2','closing-six-eighteen-zero-relay-source-20261224')
lineage=[]
for folder,files in [
 ('fifth_four_static_history',['source.201240f5.lean.txt','manifest.json','repair.json']),
 ('relay',['manifest.json']),
 ('zero_relay',['manifest.json','axiom_registry.json','definition_bindings.json']),
 ('tail_ee08/root_three_repairs',['validation.json','validate.py']),
 ('tail_ee08/ten_ten_bounded',['validation.json','validate.py'])]:
 for fn in files:lineage.append(hist(INP/folder/fn,folder+'/'+fn))
plan={'schema':'p196-completion23-source-selection-plan/v1','accepted337_core_sha256':'bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77','original_completion22_source_commit':'576bd4606dab1964ee97202e0a71885e32bab5ca','previous_targets':previous,'new_targets':new,'lineage_files':lineage,'excluded':['All nine actual Completion22 passes and all prior328 accepted modules','Unreviewed ClosingSeventeenHeadEdges772ac and ClosingSeventeenEighteenHeadsf7dec','Superseded fifth-four consumer201240f5; history only','Superseded or unselected988/68f and rejected3864 scalar history'],'scope_notes':['Every physical consumer retains its original same-Q return assumptions and actual shared prefixes.','The head helper is a conditional word-algebra lemma; no physical return existence is claimed.','The previously pending e203 j17 opening is now an actual accepted337 dependency; its old source manifest remains unchanged historical evidence.','The optional zero-relay pair was included only after all exact source bytes and independent c099 review were recovered.']}
(HERE/'selection_plan.json').write_bytes(enc(plan))
print(json.dumps({'previous_nonpasses':len(previous),'new_reviewed':len(new),'selected_modules':len(previous)+len(new),'endpoint_audits':sum(len(oldrows[r['module']]['endpoints']) for r in previous)+sum(len(r['endpoints']) for r in new),'plan_sha256':sha(enc(plan)),'compiler_calls':0,'checker_calls':0,'queries':0},indent=2))
