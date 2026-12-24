from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,re
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_fourteenth_complementary_rejection'
sha=lambda b:hashlib.sha256(b).hexdigest();norm=lambda s:' '.join(s.split())
def rec(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def header(s,n):
 x=re.search(r'^theorem '+re.escape(n)+r'\b',s,re.M);assert x,n
 return s[x.end():].split(':= by',1)[0]
specs=[('BFourteenthComplementaryRejectedPrefixDefs','87d12e525213e85767cf2846a23b4fee908f6e96ad45a1748c09a4cb44d4c884','d5182889ae957cf5f70e074102c92a024d9fe7632a1abdf7abf054d2e1bf7c3d',['next14_complete','reach14_mem','layer_four_empty','no_four_steps']),('BFourteenthComplementaryRejectedPrefixActual','4aab987dae5f1882979a0b1f8768ef980a7c6972555993c6ee117c5cedcab327','cce9c8467db77a912c61e31a208be48e8ede5e5edd3d70ac84e71f805bccef79',['fourteen_rows_prefix_impossible'])]
rows=[];sources=[]
for name,hs,ha,names in specs:
 sp=D/(name+'.lean.txt');ap=D/(name+'.ImportedAudit.lean.txt');s=sp.read_text();a=ap.read_text()
 assert rec(sp)['sha256']==hs and rec(ap)['sha256']==ha
 ex=[x.split(':=',1)[0] for x in re.split(r'^example\b',a,flags=re.M)[1:]];assert len(ex)==len(names)
 for n,t in zip(names,ex):assert norm(header(s,n))==norm(t),n
 prints=re.findall(r'^#print axioms (\S+)$',a,re.M);assert prints==['P196Research13.BFourteenthComplementaryRejectedPrefix.'+n for n in names]
 assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|unsafe)\b',s,re.M)
 rows.append({'source':rec(sp),'audit':rec(ap),'endpoints':prints});sources.append(s)
baseD=R/'p196_fourteenth_zero_prefix/BFourteenthZeroPrefixDefs.lean.txt';baseA=R/'p196_fourteenth_zero_prefix/BFourteenthZeroPrefixActual.lean.txt'
assert rec(baseD)['sha256']=='d6434ebef4e43b9a6c447b79067d06f21d92c7292a2b7e0a25f8707ea8aff2af'
assert rec(baseA)['sha256']=='f1971a9bd2f1720321ab1276372480f5424c57f21de84e51dee47dc9748b0d92'
repl=lambda s:s.replace('BFourteenthComplementaryRejectedPrefix','BFourteenthZeroPrefix')
assert repl(sources[0].split('def next14',1)[1])==baseD.read_text().split('def next14',1)[1]
for start,end in [('private def state14','private theorem actual14_input'),('private theorem target14_step',None)]:
 a=repl(sources[1]).split(start,1)[1];b=baseA.read_text().split(start,1)[1]
 if end:a=a.split(end,1)[0];b=b.split(end,1)[0]
 assert a==b
assert norm(header(sources[1],'fourteen_rows_prefix_impossible'))==norm(header(baseA.read_text(),'fourteen_rows_prefix_impossible'))
clock=ast.literal_eval(sources[0].split('def clock14 : List Nat :=',1)[1].split('\n',1)[0].strip());assert clock==[1,1,0,0,0,1,0,0,0,1,1,0,0,0]
prefixes=ast.literal_eval(sources[0].split('def source14Prefixes : List (List Nat) :=',1)[1].split('\n\n',1)[0].strip());assert prefixes==[[9,15,1],[9,15,10],[9,15,3],[9,15,12]]
projP=R/'p196_fifteenth_correlated_history/saved_fourteenth_projection.json';assert rec(projP)['sha256']=='9e6aec38c61eaae51425467097a0ca10f68a8f9c6b62758a2488f8ee24eb7a1c';proj=json.loads(projP.read_text())
for path,h in proj['pins'].items():assert rec(R/path)['sha256']==h
counts={r['depth']:{tuple(v['source']):v for v in r['source_counts']} for r in proj['depth_reports']}
saved=[{'source':p,'saved_depth3_count':counts[3][tuple(p)]['raw'],'saved_depth4_count':counts[4][tuple(p)]['raw']} for p in prefixes]
assert [v['saved_depth3_count'] for v in saved]==[16,16,8,8] and all(v['saved_depth4_count']==0 for v in saved)
script=R/'p196_fifteenth_correlated_history/inspect_saved_fourteenth.py';assert rec(script)['sha256']=='b53d464a65e677053e6a5bec4a39928e65e0c66abaeeb3e4f815c8c83fda3c95'
review={'schema':'p196-r13-independent-four-rejected14-prefix-source-review-v1','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'reviewer':'/root/frontier_audit','status':'SOURCE_API_TYPE_REVIEW_PASSED_NATIVE_PENDING','modules':rows,'baselines':[rec(baseD),rec(baseA)],'saved_projection':rec(projP),'saved_input_sha256':proj['pins'],'projection_script':rec(script),'saved_only_counts':saved,
 'checks':['All five complete imported types match their public declarations.','Completeness, reach, empty-layer proof and the fourteen-port transition/emission blocks retain the reviewed template exactly.','The clock has growth at0,1,5,9,10; all fourteen initial carries remain original.','Every actual emission is tied to q(j+1) by its complete successor join. Width8 puts the four source paired positions before the centres.','Prefix membership uses the SAME q0. The first two coefficients9,15 are common, so the third set loses no correlation.','The four final emissions are exactly11,11,0,0. No centre, parity, residue or original196 condition is inserted in the generic theorem.','Saved input hashes and original report counts match. The reviewed projection script only reads existing edges and checks their emissions; no generator is called.'],
 'qualification':'The new decide+kernel empty-layer certificate still requires actual strict compile/replay/audit. Numerical projection and source review are not native acceptance.',
 'source_mutations':0,'native_processes':0,'transition_enumerations':0,'inverse_queries':0,'projection_script_rerun':False,'new_acceptance_claim':False}
p=D/'independent_source_review.json';p.write_text(json.dumps(review,indent=2)+'\n');print(json.dumps({'status':review['status'],'review':rec(p)},indent=2))
