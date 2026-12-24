from pathlib import Path
import hashlib,json,re
base=Path('/workspace/scratch/472fcb6ef11b/rup_batch/head117_matrix')
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def norm(s): return ''.join(s.split())
source_path=base/'OuterElevenSevenPriorClockMatrix.lean.txt';audit_path=base/'ImportedAudit.lean.txt';intended_path=base/'INTENDED_TYPES.json';interface_path=base/'Interface.lean.txt';wrappers_path=base/'Wrappers.lean.txt'
source=source_path.read_text();audit=audit_path.read_text();intended=json.loads(intended_path.read_text());interface=interface_path.read_text();wrappers=wrappers_path.read_text()
assert pin(source_path)['sha256']=='75abbbaa6435ca91f424d411815b678b68c8e59b2a75ef3336539bd9494ae24f'
assert pin(audit_path)['sha256']=='bc24165dcc10c61e2ff0588f931a7d169b721e91bc3ad8dd2d019a09ff127115'
assert pin(interface_path)['sha256']=='9ccc491e135d80d08ba44df4664cd33077037256a515b2f932535a1fd5b88350'
assert pin(wrappers_path)['sha256']=='1901fb3b58f1c78f0b9257eea4dc2eabb592e47c2edc45e303a2b4723338f74c'
assert source.startswith(interface) and source.count(wrappers)==1
names=['three_step_head117_clock_matrix','canonical_head117_clock_matrix','actual196_head117_prior_clock_matrix']
assert re.findall(r'^theorem (\w+)',source,re.M)==names
assert re.findall(r'^#print axioms (\w+)',audit,re.M)==names
assert re.findall(r'^import (.+)',audit,re.M)==['P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorClockMatrix']
body=interface[interface.index(':=',interface.index('def Head117ClockMatrix'))+2:].strip()
examples=[]
for m in re.finditer(r'^example :',audit,re.M):
 end=audit.index(':=',m.start());tail=audit[end+2:];binding=re.match(r'\s*(\w+)',tail).group(1)
 examples.append((audit[m.start()+len('example :'):end].strip(),binding))
assert len(examples)==3 and len(intended['examples'])==3
raw_map={'s':'(s)','u':'((iterPairs s A 1).2)','r':'((iterPairs s A 2).2)','q':'((iterPairs s A 3).2)','A':'A','B':'(iterPairs s A 1).1','C':'(iterPairs s A 2).1','W':'(iterPairs s A 3).1'}
canonical_map={'s':'(columnSum s A)','u':'(columnSum u B)','r':'(columnSum r C)','q':'(columnSum q W)','A':'A','B':'B','C':'C','W':'W'}
applications=['Head117ClockMatrix s (iterPairs s A 1).2 (iterPairs s A 2).2 (iterPairs s A 3).2 A (iterPairs s A 1).1 (iterPairs s A 2).1 (iterPairs s A 3).1','Head117ClockMatrix (columnSum s A) (columnSum u B) (columnSum r C) (columnSum q W) A B C W']
records=[]
for index,name in enumerate(names):
 start=re.search(r'^theorem '+name+r'\b',source,re.M).start();header=source[start:source.index(':=',start)];tail=header[len('theorem '+name):].strip();groups=[]
 while tail.startswith('('):
  depth=0
  for j,ch in enumerate(tail):
   depth+=(ch=='(')-(ch==')')
   if depth==0:
    groups.append(tail[:j+1]);tail=tail[j+1:].strip();break
 assert tail.startswith(':');result=tail[1:].strip();call_at=result.index('Head117ClockMatrix');prefix=result[:call_at];application=result[call_at:]
 assert norm(application)==norm(applications[0 if index==0 else 1])
 count=[2,3,3][index];premises=[g[1:-1].split(':',1)[1].strip() for g in groups[count:]];mapping=raw_map if index==0 else canonical_map
 expanded_body=re.sub(r'\b(?:s|u|r|q|A|B|C|W)\b',lambda m:mapping[m.group(0)],body)
 expanded='∀ '+' '.join(groups[:count])+', '+' → '.join(premises)+' → '+prefix+expanded_body
 actual,binding=examples[index];planned=intended['examples'][index]
 assert binding==name and planned['name']==name
 assert norm(expanded)==norm(actual)==norm(planned['full_expanded_type']),name
 records.append({'name':name,'exact_source_header':header,'data_binders':groups[:count],'premise_binders':groups[count:],'result_universal_prefix':prefix,'matrix_argument_application':application,'matrix_substitution':mapping,'normalized_expanded_type_sha256':hashlib.sha256(norm(expanded).encode()).hexdigest(),'source_vs_audit':'MATCH','source_vs_intended_types':'MATCH','audit_endpoint_binding':binding})
report={'schema':'p196-head117-matrix-three-full-type-source-contract-review-v1','status':'SOURCE_CONTRACT_PASS_NATIVE_PENDING','source':pin(source_path),'audit':pin(audit_path),'intended_types':pin(intended_path),'fixed_interface':pin(interface_path),'preserved_wrappers':pin(wrappers_path),'matrix_definition_body':body,'checks':{'fixed_interface_is_exact_source_prefix':True,'wrapper_declarations_are_byte_identical':True,'all_three_public_names_and_order_match':True,'all_three_audit_bindings_match':True,'all_three_axiom_query_names_and_order_match':True,'all_three_expanded_types_match':True,'common_conjuncts_preserved':10,'complete_disjunctive_branches_preserved':3,'independent_canonical_width_parameters_preserved':True,'actual_universal_predecessor_binders_preserved':True},'endpoints':records,'common_conjunct_inventory':['3 <= A','4 <= W','B = A','C = W','carry s A = 0','carry r C = 0','r 0 = 5','r 1 = 13','q 0 = 11','q 1 = 7'],'branch_inventory':[{'middle_carry':0,'s_head':[1,8],'u_head':[2,16],'final_width':'W=A'},{'middle_carry':1,'s_head':[7,4],'u_head':[14,8],'final_width':'W=A+1'},{'middle_carry':1,'s_head':[7,8],'u_head':[14,17],'final_width':'W=A+1'}],'actual_row_inventory':[{'row':'s','width':'A','time':'t-3','quantifier':'universal','required_canonical_witness':True},{'row':'u','width':'B','time':'t-2','quantifier':'universal','required_canonical_witness':True},{'row':'r','width':'C','time':'t-1','quantifier':'universal','required_canonical_witness':True},{'row':'q','width':'W','time':'t','quantifier':'explicit theorem parameter','required_canonical_witness':True}],'method':'Extract the three declaration headers; preserve data/premise order; expand the fixed predicate by simultaneous literal parameter substitution; compare each complete result to the independently written audit and intended-type entry after whitespace normalization only. No logical simplification or grouping removal.','concrete_contract_gaps':[],'scope_boundary':'This is a header/full-type contract review only. Proof bodies were not re-reviewed. The direct Lean typed examples remain the required native elaboration check; no object acceptance is claimed.','operations':{'data_only_comparison':True,'native_invocations':0,'lean_invocations':0,'checker_invocations':0,'source_edits':0,'remote_writes':0},'P196':'UNRESOLVED'}
p=base/'FullTypeContractReview.json';p.write_text(json.dumps(report,indent=2)+'\n');r=pin(p);r['text']=p.read_text();print(json.dumps(r))
