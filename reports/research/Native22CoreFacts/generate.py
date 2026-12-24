#!/usr/bin/env python3
"""Project only the exact saved22 core facts; no trajectory search or solver."""
from pathlib import Path
import hashlib, json, re
ROOT=Path(__file__).resolve().parent
INPUT=ROOT/'input'
OUT=ROOT/'lean/P196/FoldedDFAMonitor/Native22CoreFacts'
NS='Agent104.DFASafety.Native22CoreFacts'
MOD='P196.FoldedDFAMonitor.Native22CoreFacts'
def read(name): return json.loads((INPUT/name).read_text())
def key(x): return json.dumps(x,separators=(',',':'))
def word(w):
 p,c=w
 return '⟨['+', '.join(map(str,p))+'], '+('none' if c is None else 'some '+str(2*c))+'⟩'
def words_in(s):
 return [[list(map(int,a.split(','))) if a.strip() else [],None if b=='none' else int(b[5:])//2] for a,b in re.findall(r'⟨\[([\d, ]*)\], (none|some \d+)⟩',s)]
def lean_namespace(mod):
 assert mod.startswith('P196.FoldedDFAMonitor.')
 return 'Agent104.DFASafety.'+mod.removeprefix('P196.FoldedDFAMonitor.')
def header(imports,namespace=NS):
 return '\n'.join('import '+x for x in sorted(set(imports)))+'\n\nnamespace '+namespace+'\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\nopen Agent104.DFASafety.FinitePrefixCertificate\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 16000000\n\n'
files={}
def put(name,s):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
 files[str(p.relative_to(ROOT))]={'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()}
def finish(s,namespace,endpoints):
 return s+'\n'+''.join('#print axioms '+e+'\n' for e in endpoints)+'end '+namespace+'\n'
heads=read('accepted_heads.json');tails=read('accepted_tail_words.json');known={**tails,**heads}
graph=read('needed_negative_graph.json');nodes=graph['nodes'];order=graph['order']
units=read('selected_units.json');negatives=read('selected_negative_chains.json')
prefix=read('selected_prefix_witnesses.json');physical=read('selected_physical_edges.json')
assert len(negatives)==1716 and len(units['positive'])==17 and len(prefix)==30 and len(physical)==12
assert len(set(key(x['fold']) for x in negatives))==1716
assert len(order)==4636 and len(set(order))==4636 and all(k in nodes for k in order)
base_needed={key(t['fold']) for t in negatives if key(t['fold']) in known}
base_needed.update(key(n['next']) for n in nodes.values() if n['next'] is not None and key(n['next']) not in nodes)
base_needed.update(key(x['negative_fold']) for x in prefix)
assert base_needed<=known.keys()
base_keys=sorted(base_needed);all_keys=base_keys+order;indices={k:i for i,k in enumerate(all_keys)}
assert len(indices)==len(all_keys)
B=len(base_keys);T=len(all_keys);C=len(order);parents=[]
for i,k in enumerate(order,B):
 n=nodes[k];j=None if n['next'] is None else indices[key(n['next'])]
 assert j is None or j<i
 parents.append(j)
word_chunks=[]
for part,lo in enumerate(range(0,T,128)):
 name='WordData.Part'+str(part).zfill(2);namespace=NS+'.'+name
 chunk=all_keys[lo:lo+128]
 z=header(['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],namespace)
 z+='def words : Array Word := #[\n  '+',\n  '.join(word(json.loads(k)) for k in chunk)+'\n]\n\n'
 z+='theorem word_count : words.size = '+str(len(chunk))+' := by\n  decide +kernel\n'
 put(name.replace('.','/')+'.lean',finish(z,namespace,['word_count']))
 word_chunks.append((name,lo,len(chunk)))
parent_chunks=[]
for part,lo in enumerate(range(0,C,256)):
 name='ParentData.Part'+str(part).zfill(2);namespace=NS+'.'+name
 chunk=parents[lo:lo+256]
 z=header(['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'],namespace)
 z+='def parents : Array (Option Nat) := #['+', '.join('none' if j is None else 'some '+str(j) for j in chunk)+']\n\n'
 z+='theorem parent_count : parents.size = '+str(len(chunk))+' := by\n  decide +kernel\n'
 put(name.replace('.','/')+'.lean',finish(z,namespace,['parent_count']))
 parent_chunks.append((name,lo,len(chunk)))
s=header([MOD+'.GraphSoundness',MOD+'.SelectedData']+[MOD+'.'+x[0] for x in word_chunks+parent_chunks])
s+='/-! Indexed access to the exact saved suffix graph. Each lookup reduces only its bounded literal chunk. -/\n\n'
s+='def baseCount : Nat := '+str(B)+'\ndef totalCount : Nat := '+str(T)+'\n\n'
s+='def wordAt (i : Nat) : Word :=\n'
for name,lo,n in word_chunks:s+='  if i < '+str(lo+n)+' then '+name+'.words.getD (i - '+str(lo)+') ⟨[], none⟩ else\n'
s+='  ⟨[], none⟩\n\n'
s+='def parentAt (i : Nat) : Option Nat :=\n  let j := i - baseCount\n'
for name,lo,n in parent_chunks:s+='  if j < '+str(lo+n)+' then '+name+'.parents.getD (j - '+str(lo)+') none else\n'
s+='  none\n\n'
s+='def negativeIndices : List Nat := ['+', '.join(str(indices[key(x['fold'])]) for x in negatives)+']\n\n'
s+='theorem index_count : negativeIndices.length = 1716 := by\n  decide +kernel\n'
put('Data.lean',finish(s,NS,['index_count']))
def row_expression(info):
 if 'certificate_index' in info:
  ix=info['certificate_index'];r='(Agent104.DFASafety.TwentyStateLowerBound.certificate.negative ⟨'+str(ix)+', by decide⟩)'
  checked='(Agent104.DFASafety.TwentyStateLowerBound.negative_transitions_checked ⟨'+str(ix)+', by decide⟩)'
 else:
  r=lean_namespace(info['module'])+'.'+info['row'];checked=r+'_checked'
 return r,checked
def reused_proof(info):
 r,checked=row_expression(info)
 if info['index']==0 or key(info['word']) in heads:
  return 'exact badChain_rejected M hc hs '+r+'.initial '+r+'.tail '+checked
 return 'exact Agent104.DFASafety.NativeContinuation.badChain_all_rejected M hc hs\n      '+r+'.initial '+r+'.tail '+checked+' _ (by decide +kernel)'
base_modules=[]
for part,lo in enumerate(range(0,B,64)):
 ks=base_keys[lo:lo+64];name='Base.Part'+str(part).zfill(2);namespace=NS+'.'+name
 im=[MOD+'.Data','P196.FoldedDFAMonitor.NativeContinuation.Core']+[known[k]['module'] for k in ks]
 s=header(im,namespace)
 s+='def words : List Word := [\n  '+',\n  '.join(word(json.loads(k)) for k in ks)+'\n]\n\n'
 s+='theorem words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :\n    ∀ w ∈ words, ¬ M.accepts w := by\n  intro w hw\n  change w ∈ ['+', '.join(word(json.loads(k)) for k in ks)+'] at hw\n'
 for k in ks:s+='  rcases List.mem_cons.mp hw with h | hw\n  · subst w\n    '+reused_proof(known[k])+'\n'
 s+='  cases hw\n\n'
 s+='theorem word_index_mem : ∀ j : Fin '+str(len(ks))+', wordAt ('+str(lo)+' + j.val) ∈ words := by\n  decide +kernel\n'
 put(name.replace('.','/')+'.lean',finish(s,namespace,['words_rejected','word_index_mem']));base_modules.append(name)
s=header([MOD+'.Data',MOD+'.Assembly']+[MOD+'.'+x for x in base_modules])
s+='def reusedWords : List Word :=\n  '+' ++\n  '.join(x+'.words' for x in base_modules)+'\n\n'
s+='private theorem append_all {α : Type} {P : α → Prop} {xs ys : List α}\n    (hx : ∀ a ∈ xs, P a) (hy : ∀ a ∈ ys, P a) : ∀ a ∈ xs ++ ys, P a := by\n  intro a ha\n  rcases List.mem_append.mp ha with h | h\n  · exact hx a h\n  · exact hy a h\n\n'
expr='('+base_modules[-1]+'.words_rejected M hc hs)'
for mod in reversed(base_modules[:-1]):expr='(append_all ('+mod+'.words_rejected M hc hs) '+expr+')'
s+='theorem reused_words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :\n    ∀ w ∈ reusedWords, ¬ M.accepts w := by\n  exact '+expr+'\n\n'
s+='theorem base_words_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M) :\n    ∀ i, i < baseCount → ¬ M.accepts (wordAt i) := by\n  intro i hi\n  exact reused_words_rejected M hc hs _ (base_indices_mem ⟨i, hi⟩)\n'
s=s.replace('  exact reused_words_rejected M hc hs _ (base_indices_mem ⟨i, hi⟩)\n','  change i < '+str(B)+' at hi\n')
for pos,mod in enumerate(base_modules):
 lo=pos*64;size=min(64,B-lo);last=pos==len(base_modules)-1
 if not last:s+='  by_cases h'+str(pos)+' : i < '+str(lo+size)+'\n  · '
 else:s+='  '
 indent='    ' if not last else '  '
 s+='have hm := finite_block_apply (fun n => wordAt n ∈ '+mod+'.words)\n'
 s+=indent+'  '+str(lo)+' '+str(size)+' '+mod+'.word_index_mem i (by omega) (by omega)\n'
 s+=indent+'exact '+mod+'.words_rejected M hc hs _ hm\n'
put('ReusedFacts.lean',finish(s,NS,['reused_words_rejected','base_words_rejected']))

check_parts=[]
for part,lo in enumerate(range(0,C,32)):
 size=min(32,C-lo);offset=B+lo;name='Checks.Part'+str(part).zfill(3);namespace=NS+'.'+name
 s=header([MOD+'.Data'],namespace)
 s+='theorem entries_checked : ∀ j : Fin '+str(size)+',\n    EntryValid wordAt ('+str(offset)+' + j.val) (parentAt ('+str(offset)+' + j.val)) := by\n  decide +kernel\n'
 put(name.replace('.','/')+'.lean',finish(s,namespace,['entries_checked']));check_parts.append((name,offset,size))
s=header(['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'])
s+='theorem finite_block_apply (P : Nat → Prop) (offset size : Nat)\n    (hf : ∀ j : Fin size, P (offset + j.val))\n    (i : Nat) (hlo : offset ≤ i) (hhi : i < offset + size) : P i := by\n  have he : offset + (i - offset) = i := by omega\n  have hx := hf ⟨i - offset, by omega⟩\n  exact he ▸ hx\n'
put('Assembly.lean',finish(s,NS,['finite_block_apply']))
s=header([MOD+'.Assembly'])
s+='theorem finite_interval_join (P : Nat → Prop) (lo mid hi : Nat)\n    (left : ∀ i, lo ≤ i → i < mid → P i)\n    (right : ∀ i, mid ≤ i → i < hi → P i) :\n    ∀ i, lo ≤ i → i < hi → P i := by\n  intro i hlo hhi\n  by_cases h : i < mid\n  · exact left i hlo h\n  · exact right i (Nat.le_of_not_lt h) hhi\n'
put('IntervalAssembly.lean',finish(s,NS,['finite_interval_join']))
s=header([MOD+'.Data',MOD+'.IntervalAssembly']+[MOD+'.'+x[0] for x in check_parts])
s+='attribute [local irreducible] EntryValid wordAt parentAt\n\n'
s+='theorem new_entries_checked (i : Nat) (hlo : baseCount ≤ i) (hhi : i < totalCount) :\n    EntryValid wordAt i (parentAt i) := by\n  change '+str(B)+' ≤ i at hlo\n  change i < '+str(T)+' at hhi\n'
def cover_checked(parts,indent='    '):
 P='(fun n => EntryValid wordAt n (parentAt n))'
 if len(parts)==1:
  mod,offset,size=parts[0]
  return indent+'(finite_block_apply '+P+' '+str(offset)+' '+str(size)+' '+mod+'.entries_checked)'
 mid=len(parts)//2;lo=parts[0][1];cut=parts[mid][1];hi=parts[-1][1]+parts[-1][2]
 return (indent+'(finite_interval_join '+P+' '+str(lo)+' '+str(cut)+' '+str(hi)+'\n'+
   cover_checked(parts[:mid],indent+'  ')+'\n'+cover_checked(parts[mid:],indent+'  ')+')')
s+='  exact\n'+cover_checked(check_parts)+' i hlo hhi\n'
put('CheckedGraph.lean',finish(s,NS,['new_entries_checked']))
projection_parts=[]
for part,lo in enumerate(range(0,len(negatives),64)):
 name='ProjectionParts.Part'+str(part).zfill(2);namespace=NS+'.'+name
 selected=negatives[lo:lo+64]
 s=header([MOD+'.Data'],namespace)
 s+='def words : List Word := [\n  '+',\n  '.join(word(x['fold']) for x in selected)+'\n]\n\n'
 s+='def indices : List Nat := ['+', '.join(str(indices[key(x['fold'])]) for x in selected)+']\n\n'
 s+='theorem projection_exact : words = indices.map wordAt := by\n  decide +kernel\n\n'
 s+='theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by\n  decide +kernel\n'
 put(name.replace('.','/')+'.lean',finish(s,namespace,['projection_exact','indices_bounded']))
 projection_parts.append(name)
s=header([MOD+'.Data']+[MOD+'.'+x for x in projection_parts])
s+='def projectedNegativeWords : List Word :=\n  '+' ++\n  '.join(x+'.words' for x in projection_parts)+'\n\n'
s+='theorem negative_projection_exact : selectedNegativeWords = projectedNegativeWords := by\n  rfl\n'
put('Projection.lean',finish(s,NS,['negative_projection_exact']))
s=header([MOD+'.ReusedFacts',MOD+'.CheckedGraph',MOD+'.Projection'])
s+='theorem selected_negative_words_rejected {N : Nat} (M : DFA N)\n    (hc : Closed M) (hs : Safe M) :\n    ∀ w ∈ selectedNegativeWords, ¬ M.accepts w := by\n  have hall := checked_entries_rejected M hc hs wordAt parentAt baseCount totalCount\n    (base_words_rejected M hc hs) new_entries_checked\n  intro w hw\n  rw [negative_projection_exact] at hw\n  simp only [projectedNegativeWords, List.mem_append] at hw\n  rcases hw with '+' | '.join('h' for _ in projection_parts)+'\n'
for part in projection_parts:
 s+='  · rw ['+part+'.projection_exact] at h\n    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h\n    exact hall i ('+part+'.indices_bounded i hi)\n'
put('Negatives.lean',finish(s,NS,['selected_negative_words_rejected']))

edge_index=read('accepted_edges.json')
for mod,src in read('accepted_native_samples_sources.json').items():
 for name,data in re.findall(r'def (row\d+) : NegativeWitness := ([^\n]+)',src):
  ws=words_in(data)
  for i,(a,b) in enumerate(zip(ws,ws[1:])):edge_index.setdefault(key([a,b]),dict(module=mod,row=name,index=i,kind='badChain'))
for fn,src in read('generic21_sources.json').items():
 for name,data in re.findall(r'def (row\d+) : NegativeWitness := ([^\n]+)',src):
  ws=words_in(data)
  for i,(a,b) in enumerate(zip(ws,ws[1:])):edge_index.setdefault(key([a,b]),dict(module='P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.'+fn[:-5],row=name,index=i,kind='badChain'))
src=(INPUT/'generic20_data.lean').read_text()
for ix,data in re.findall(r'-- Negative witness (\d+);[^\n]*\n\s*([^\n]+)',src):
 ws=words_in(data)
 for i,(a,b) in enumerate(zip(ws,ws[1:])):edge_index.setdefault(key([a,b]),dict(module='P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks',certificate_index=int(ix),index=i,kind='badChain'))
edge_refs=[edge_index.get(key([x['source'],x['target']])) for x in physical]
s=header([MOD+'.Data','P196.FoldedDFAMonitor.ActualPositiveSamples.Collection']+[x['module'] for x in edge_refs if x])
s+='theorem selected_positive_words_mem :\n    ∀ w ∈ selectedPositiveWords, w ∈ ActualPositiveSamples.saved31Words := by\n  decide +kernel\n\n'
s+='theorem selected_positive_words_accepted {N : Nat} (M : DFA N) (hc : Closed M)\n    (hseed : M.accepts ⟨[7], some 18⟩) : ∀ w ∈ selectedPositiveWords, M.accepts w := by\n  intro w hw\n  exact ActualPositiveSamples.saved31Words_accepted M hc hseed w (selected_positive_words_mem w hw)\n\n'
for i,(e,ref) in enumerate(zip(physical,edge_refs)):
 a,b=word(e['source']),word(e['target'])
 s+='private theorem physical'+str(i).zfill(2)+' : Ready '+a+' ∧ stepWord '+a+' = '+b+' := by\n'
 if ref is None:s+='  decide +kernel\n\n'
 elif 'edge' in ref:s+='  exact '+lean_namespace(ref['module'])+'.'+ref['edge']+'_valid\n\n'
 else:
  r,checked=row_expression(ref)
  s+='  exact NativeSamples.badChain_edge '+r+'.initial '+r+'.tail\n    '+checked+' ('+a+', '+b+') (by decide +kernel)\n\n'
s+='theorem selected_physical_edges_valid :\n    ∀ e ∈ selectedPhysicalEdges, Ready e.1 ∧ stepWord e.1 = e.2 := by\n  intro e he\n  change e ∈ ['+', '.join('('+word(x['source'])+', '+word(x['target'])+')' for x in physical)+'] at he\n'
for i in range(12):s+='  rcases List.mem_cons.mp he with h | he\n  · subst e\n    exact physical'+str(i).zfill(2)+'\n'
s+='  cases he\n\n'
s+='theorem selected_physical_edges_respected {N : Nat} (M : DFA N) (hc : Closed M) :\n    ∀ e ∈ selectedPhysicalEdges, M.accepts e.1 → M.accepts e.2 := by\n  intro e he\n  exact NativeSamples.physical_edge_respected M hc e (selected_physical_edges_valid e he)\n'
put('PositiveAndPhysical.lean',finish(s,NS,['selected_positive_words_mem','selected_positive_words_accepted','selected_physical_edges_valid','selected_physical_edges_respected']))

anchors=[[2,15,3],[2,15],[1,7,11],[1,7],[10,6],[10],[18],[],[9,3],[9],[18,7],[4],[6],[7],[15],[1],[10,6,14],[9,16],[5],[2,15,3,2]]
required=[[x['key'][1],x['key'][2]] for x in units['anchor']]
assert len(required)==20
for p,l in required:
 ix=anchors.index(p)
 assert l==(0 if ix==7 else ix+1 if ix<7 else ix)
s=header([MOD+'.ReusedFacts','P196.FoldedDFAMonitor.ActualPositiveSamples.Collection','P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NativeAnchorNormalFormN'])
s+='open Agent104.DFASafety.TwentyOneStateLowerBound\n\n'
s+='theorem selected_required_prefixes_eq {N : Nat} (M : DFA N) (hlabels : NativeAnchorLabelsN M) :\n    ∀ e ∈ selectedRequiredPrefixes, (M.run M.start e.1).val = e.2 := by\n  intro e he\n  change e ∈ ['+', '.join('(['+', '.join(map(str,p))+'], '+str(l)+')' for p,l in required)+'] at he\n'
for p,l in required:
 ix=anchors.index(p)
 s+='  rcases List.mem_cons.mp he with h | he\n  · subst e\n    exact hlabels ⟨'+str(ix)+', by decide⟩\n'
s+='  cases he\n\n'
def nums(xs):return '['+', '.join(map(str,xs))+']'
for i,x in enumerate(prefix):
 cand=nums(x['candidate_prefix']);base=nums(x['base_prefix']);suffix=nums(x['suffix_pairs'])
 center='none' if x['lean_coefficient_center'] is None else 'some '+str(x['lean_coefficient_center'])
 label=x['fixed_label'];ix=x['base_index'];assert anchors[ix]==x['base_prefix']
 positive_cand=x['orientation']=='candidate_positive'
 p,q=(cand,base) if positive_cand else (base,cand)
 s+='private theorem exclusion'+str(i).zfill(2)+' {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)\n    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :\n    (M.run M.start '+cand+').val ≠ '+str(label)+' := by\n'
 s+='  have hp : M.accepts ⟨'+p+' ++ '+suffix+', '+center+'⟩ :=\n    ActualPositiveSamples.saved31Words_accepted M hc hseed _ (by decide +kernel)\n'
 s+='  have hn : ¬ M.accepts ⟨'+q+' ++ '+suffix+', '+center+'⟩ :=\n    reused_words_rejected M hc hs _ (by decide +kernel)\n'
 s+='  have hd := common_suffix_distinguishes M '+p+' '+q+' '+suffix+' ('+center+') hp hn\n'
 s+='  have ha : (M.run M.start '+base+').val = '+str(label)+' := hlabels ⟨'+str(ix)+', by decide⟩\n'
 s+='  intro he\n  apply hd\n  apply Fin.ext\n  exact '+('he.trans ha.symm' if positive_cand else 'ha.trans he.symm')+'\n\n'
s+='theorem selected_prefix_exclusions_valid {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)\n    (hseed : M.accepts ⟨[7], some 18⟩) (hlabels : NativeAnchorLabelsN M) :\n    ∀ e ∈ selectedPrefixExclusions, (M.run M.start e.1).val ≠ e.2 := by\n  intro e he\n  change e ∈ ['+', '.join('('+nums(x['candidate_prefix'])+', '+str(x['fixed_label'])+')' for x in prefix)+'] at he\n'
for i in range(30):s+='  rcases List.mem_cons.mp he with h | he\n  · subst e\n    exact exclusion'+str(i).zfill(2)+' M hc hs hseed hlabels\n'
s+='  cases he\n'
put('PrefixFacts.lean',finish(s,NS,['selected_required_prefixes_eq','selected_prefix_exclusions_valid']))

for name in ['GraphSoundness.lean','SelectedData.lean']:
 p=OUT/name;raw=p.read_bytes()
 files[str(p.relative_to(ROOT))]={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'scope':'handwritten_or_frozen_shared_source'}
state={'schema':'p196-selected22-finite-facts-generation-v1','status':'GENERATED_NOT_CANONICALLY_VERIFIED',
 'core_payload_commit':'ee10fb7f271492b4dd714b695bf6c35349e1a3e5','selected_negative_words':1716,
 'previously_accepted_selected_words':812,'base_words':B,'new_graph_words':C,'new_graph_edges':4013,
 'new_forbidden_leaves':623,'physical_edges_reused':sum(x is not None for x in edge_refs),
 'base_modules':base_modules,'check_parts':check_parts,'projection_parts':projection_parts,'files':files,'new_trajectory_probes':0,
 'solver_calls':0,'p196_status':'UNRESOLVED'}
(ROOT/'generation_manifest.json').write_text(json.dumps(state,indent=2)+'\n')
(INPUT/'ordered_base_keys.json').write_text(json.dumps(base_keys,indent=2)+'\n')
(INPUT/'accepted_physical_index.json').write_text(json.dumps(edge_index,indent=2)+'\n')
print(json.dumps({k:v for k,v in state.items() if k not in ('files','base_modules','check_parts')}))
