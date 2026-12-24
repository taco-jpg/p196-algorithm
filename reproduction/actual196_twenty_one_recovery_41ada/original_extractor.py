"""Select a compact exact20-state contradiction from saved graph witnesses.
Only saved chain bytes are selected; no trajectory or solver is run.
"""
from pathlib import Path
import json,hashlib
ROOT=Path('/workspace/scratch/41adaf5a294f');OUT=Path(__file__).resolve().parent
PATHS={'graph':ROOT/'defect_research/short_positive_extension19/finite_graph_v3.json','samples':ROOT/'native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json','base':ROOT/'defect_research/actual196_twenty_prefix_certificate.json','short':ROOT/'defect_research/short_positive_extension19/data.json'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def key(f):return tuple(f[0]),f[1]
def fold(s):return [[int(s[i])+int(s[-1-i])for i in range(len(s)//2)],None if len(s)%2==0 else int(s[len(s)//2])]
def main():
 g=json.loads(PATHS['graph'].read_text());sample=json.loads(PATHS['samples'].read_text());base=json.loads(PATHS['base'].read_text());short=json.loads(PATHS['short'].read_text());vertices=g['vertices'];edges={tuple(r['pair']):r for r in g['edges']};bidx=g['base_indices']
 positives={i:fold(str(n))for i,n in enumerate(base['positive_integer_chain'])};positives.update({r['time']:r['fold']for r in short['rows']});positive_time={key(f):t for t,f in positives.items()}
 chains={key(x['fold']):{'integers':x['integers'],'provenance':'saved31_dataset'}for x in sample['negative_chains']}
 for r in g['edges']:
  w=r['witness']
  if 'chain'in w and key(w['w'])not in chains:chains[key(w['w'])]={'integers':w['chain'],'provenance':'legacy27_graph'}
 oldneg={key(x['fold']):i for i,x in enumerate(base['termination_chains'])};negativeheads={};rows=[]
 def add_negative(neg):
  k=key(neg)
  if k not in negativeheads:negativeheads[k]={'index':len(negativeheads),'fold':neg,**chains[k],'reuse_twenty_negative_index':oldneg.get(k)}
  return negativeheads[k]['index']
 def normalize(row):
  w=row['witness'];u=w.get('positive_index',w.get('u'));v=w.get('negative_index',w.get('v'))
  if u is None:u=vertices.index(w['positive_prefix']);v=vertices.index(w['negative_prefix'])
  suffix=w.get('suffix_pairs',w.get('s'));center=w.get('ordinary_center',w.get('c'));pos=[vertices[u]+suffix,center];neg=[vertices[v]+suffix,center]
  if 'positive_fold'in w:assert pos==w['positive_fold']
  if 'negative_fold'in w:assert neg==w['negative_fold']
  if 'w'in w:assert neg==w['w']
  assert key(pos)in positive_time and key(neg)in chains
  return {'positive_prefix':vertices[u],'negative_prefix':vertices[v],'suffix_pairs':suffix,'ordinary_center':center,'positive_time':positive_time[key(pos)],'positive_fold':pos,'negative_fold':neg,'negative_index':add_negative(neg),'origin':row['origin'],'graph_pair':row['pair']}
 queries=[]
 for query,forced in [([6,13],19),([4,11],16),([13],17),([6,10,4,4,6],10)]:
  q=vertices.index(query);requirements=[]
  for a,b in enumerate(bidx):
   if a==forced:continue
   other=b
   if query==[6,10,4,4,6]and a in[16,19]:other=vertices.index([4,11]if a==16 else[6,13])
   pair=tuple(sorted((q,other)));row=normalize(edges[pair]);number=len(rows);rows.append(row);requirements.append({'excluded_anchor':a,'comparison_row':number,'comparison_other_prefix':vertices[other]})
  queries.append({'prefix':query,'forced_anchor':forced,'requirements':requirements})
 final_index=add_negative([[13,11],None]);physical=sample['implications'][3050];assert physical==[[[18,7],2],[[9,16,11],None]]
 report={'schema':'p196-exact20-contradiction-compact-slice-v1','status':'COMPUTED_SLICE_LEAN_PENDING','source_pins':{k:{'path':str(p.relative_to(ROOT)),'sha256':sha(p)}for k,p in PATHS.items()},'extractor_sha256':sha(Path(__file__)),'base_prefixes':base['prefixes'],'queries':queries,'comparisons':rows,'negative_witnesses':list(negativeheads.values()),'positive_times':sorted({r['positive_time']for r in rows}|{19}),'closure_edge':{'saved_implication_index':3050,'source':physical[0],'target':physical[1]},'final_rejected_negative_index':final_index,'assumptions':['Original DFA with exactly20 TOTAL pair states','Original FinitePrefixCertificate.Closed','Original FinitePrefixCertificate.Safe','Acceptance of actual196 seed ([7],some18)'],'proof_outline':['Reuse existing20-prefix injectivity and finite state coverage.','Use19 recorded inequalities each to force runs of [6,13],[4,11],[13] to anchors19,16,17 respectively.','Use17 direct anchor inequalities plus the two established substitute-prefix identities to force run(time19 prefix) to anchor10=[18,7].','Actual time19 acceptance at ordinary center2 transfers to ([18,7],2).','Saved physical edge3050 and original Closed force acceptance of ([9,16,11],none).','run([13])=run([9,16]) transfers the same suffix11 acceptance to ([13,11],none), contradicting its saved terminating witness.'],'new_trajectories':0,'new_solver_calls':0,'long_checkpoint_acceptance_required':False}
 target=OUT/'certificate.json'
 with target.open('x')as f:json.dump(report,f,indent=2);f.write('\n')
 summary={'comparisons':len(rows),'negative_heads':len(negativeheads),'existing_twenty_negatives_reused':sum(x['reuse_twenty_negative_index']is not None for x in negativeheads.values()),'fresh_saved_heads':sum(x['reuse_twenty_negative_index']is None for x in negativeheads.values()),'total_saved_negative_edges':sum(len(x['integers'])-1 for x in negativeheads.values()),'positive_times':report['positive_times'],'long_checkpoint_required':False,'certificate_sha256':sha(target),'physical_edge3050':physical,'final_negative':report['negative_witnesses'][final_index]}
 (OUT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
