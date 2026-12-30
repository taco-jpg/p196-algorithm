function auditThirteenParametersFinite(I,H) {
 const checks=[],failures=[],trees=[],parts=[],stages=[],declarations=[],provenance=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>{const r={name,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);if(!pass)failures.push(name);};
 const identity=x=>{const p=H.pin(typeof x==="string"?x:JSON.stringify(x)+"\n");return {bytes:p.bytes,sha256:p.sha256};};
 const prefix="P196.W20ScalarT240.Terminal22N12ThirteenParameters",ns="W20ScalarT240.Terminal22N12ThirteenParameters";
 const allowed=[[5,1],[6,0],[9,1],[10,0],[10,1],[11,0],[14,1],[15,0],[15,1]];
 const byModule=Object.fromEntries(I.files.map(f=>[f.module,f]));
 function parseTree(s) {
  let p=0;const balances=[];const ws=()=>{while(p<s.length&&/\s/.test(s[p]))p++;};
  function term(){ws();if(s[p]==="("){p++;const a=term();ws();if(s[p++]!==")")throw Error("tree close");return a;}
   if(s.startsWith(".empty",p)){p+=6;return [];}
   if(!s.startsWith(".node",p))throw Error("tree token "+s.slice(p,p+20));p+=5;
   const l=term();ws();if(s[p]!=="[")throw Error("row start");const end=s.indexOf("]",p);
   if(end<0)throw Error("row end");const q=JSON.parse(s.slice(p,end+1));p=end+1;
   if(!Array.isArray(q)||!q.every(x=>Number.isInteger(x)))throw Error("nonliteral");
   const r=term();balances.push([l.length,r.length]);return l.concat([q],r);
  }
  const rows=term();ws();if(p!==s.length)throw Error("trailing tree");return {rows,balances};
 }
 function declarationList(text) {
  const starts=[...text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)];
  return starts.map((m,i)=>{let end=i+1<starts.length?starts[i+1].index:text.length;
   const tail=text.slice(m.index,end),stop=tail.search(/^#print axioms |^end /m);if(stop>=0)end=m.index+stop;
   const full=text.slice(m.index,end).trimEnd()+"\n",split=full.indexOf(" :=");
   if(split<0)throw Error("assignment "+m[1]);return {name:m[1],full,type:full.slice(0,split),body:full.slice(split+3)};
  });
 }
 const header=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
 function inspect(module,imports,count) {
  const f=byModule[module];check("source_present_"+module,!!f);if(!f)return [];
  check("source_full_pin_"+module,eq(H.pin(f.text),f.pin));
  const ir=I.index.files.find(x=>x.module===module);
  check("index_pin_"+module,!!ir&&ir.git_blob===f.pin.git_blob&&ir.bytes===f.pin.bytes&&ir.sha256===f.pin.sha256);
  check("source_not_invoked_"+module,ir.status==="NOT_INVOKED");
  check("complete_header_"+module,f.text.startsWith(header(imports)));
  check("complete_footer_"+module,f.text.endsWith("\nend "+ns+"\n"));
  check("no_bypass_"+module,!/^\s*(axiom|unsafe|opaque)\b|\bsorry\b|\badmit\b|native_decide|skipKernel/m.test(f.text));
  const ds=declarationList(f.text);check("declaration_count_"+module,ds.length===count);
  for(const d of ds)declarations.push({module,name:d.name,complete:identity(d.full),type:identity(d.type),body:identity(d.body)});
  return ds;
 }
 check("exact30_source_files",I.files.length===30&&new Set(I.files.map(x=>x.module)).size===30);
 check("index_data_pin",eq(I.index.data,I.dataPin));
 check("index_generator_pin",eq(I.index.generator,I.generator.pin));
 check("allowed9_exact",eq(I.data.allowed_pairs,allowed));
 const gd=inspect(prefix+"Guards",["P196.W20ScalarT240.PrefixTreeMembership","P196.W20ScalarT240.HeadDomains"],1);
 const guard='def parameterGuard (s : Nat) (q : List Nat) : Bool :=\n  (decide (headDigit q ∈ headDomain s) &&\n    (if s = 27 then decide (q.take 7 = [14,13,6,4,6,5,2]) else true)) &&\n    (if s = 36 then decide (q.getD 4 0 = 13) else true)\n';
 check("complete_guard_only_head_full27_fifth36",gd[0]?.full===guard);
 const sd=inspect(prefix+"Seeds",[prefix+"Guards"],4);
 const seedHead='def allowedParameters : List (Nat × Nat) := ['+allowed.map(p=>"("+p.join(",")+")").join(",")+']\n';
 check("full_allowed_definition",sd[0]?.full===seedHead);
 check("full_parameter_seed_definition",sd[1]?.full==='def parameterSeed (V K : Nat) : List Nat :=\n  [18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10]\n');
 check("full_bad_seed_definition",sd[2]?.full==="def badSeeds : List (List Nat) := "+JSON.stringify(I.data.stages[0].states)+"\n");
 const seedCover='theorem badSeedCover : ∀ V : Fin 19, ∀ K : Fin 2,\n    5 ≤ V.val → V.val ≤ 16 → (V.val = 5 → K.val = 1) →\n    (V.val = 16 → K.val = 0) → (V.val,K.val) ∉ allowedParameters →\n    parameterSeed V.val K.val ∈ badSeeds := by\n  decide +kernel\n';
 check("full_seed_cover_all38_bounded_values",sd[3]?.full===seedCover);
 check("one_seed_print",eq(byModule[prefix+"Seeds"].text.match(/^#print axioms .+$/gm),["#print axioms badSeedCover"]));
 const full=I.filtered,original=I.original,unrestricted=I.suffix.all_unrestricted_stages;
 check("original42_parameter_records",original.parameters.length===42);
 check("original_parameter_domains",original.parameters.every(p=>Number.isInteger(p.V)&&Number.isInteger(p.K)&&(p.K===0||p.K===1)&&
  (p.E===6?p.V>=6&&p.V<=16&&(p.V!==16||p.K===0):p.E===15&&p.V>=5&&p.V<=15&&(p.V!==5||p.K===1))));
 check("original_parameter_labels_unique",new Set(original.parameters.map(p=>[p.E,p.V,p.K].join(","))).size===42);
 check("original22_unique_VK_labels",new Set(original.parameters.map(p=>[p.V,p.K].join(","))).size===22);
 check("original_parameter_row_scalar_formula",original.parameters.every(p=>eq(p.row,[18,11,6,13,16,15,9,7,5+Math.floor((p.V+p.K)/10),(p.V+1)%10+(p.V+p.K)%10])));
 const isAllowed=p=>allowed.some(([v,k])=>p.V===v&&p.K===k);
 const badCases=original.parameters.filter(p=>!isAllowed(p));
 check("all25_bad_parameter_records",badCases.length===25&&eq(badCases,I.data.bad_parameter_cases));
 const badRows=new Set(badCases.map(p=>JSON.stringify(p.row)));
 check("bad13_unique_rows",badRows.size===13);
 check("early_original22_through31",eq(original.early_stages.map(s=>s.phase),[22,23,24,25,26,27,28,29,30,31]));
 const early31=original.early_stages.at(-1),saved31=unrestricted.find(s=>s.phase===31),mapping=original.at31_mapping_to_saved;
 check("phase31_mapping103_to106",early31.states.length===103&&saved31.states.length===106&&mapping.length===103);
 check("phase31_mapping_injective",new Set(mapping).size===103&&mapping.every(x=>Number.isInteger(x)&&x>=0&&x<106));
 for(let i=0;i<mapping.length;i++)check("phase31_exact_saved_row_"+i,eq(early31.states[i],saved31.states[mapping[i]]));
 const oldToEarly=new Map(mapping.map((old,i)=>[old,i]));
 const merged=original.early_stages.concat(unrestricted.filter(s=>s.phase>31&&s.phase<=45).map(s=>s.phase===32?{
  ...s,edges:s.edges.filter(e=>oldToEarly.has(e[0])).map(([i,c,j])=>[oldToEarly.get(i),c,j])}:s));
 check("merged24_source_stages",eq(merged.map(s=>s.phase),Array.from({length:24},(_,i)=>i+22)));
 let active=merged[0].states.flatMap((q,i)=>badRows.has(JSON.stringify(q))?[i]:[]);
 const reconstructed=[{phase:22,states:active.map(i=>merged[0].states[i]),edges:[]}],indices=[{phase:22,indices:active}];
 for(let j=1;j<merged.length;j++){
  const srcMap=new Map(active.map((v,i)=>[v,i])),m=merged[j];
  const selected=m.edges.filter(e=>srcMap.has(e[0])&&(m.phase!==36||m.states[e[2]][4]===13));
  const next=[...new Set(selected.map(e=>e[2]))].sort((a,b)=>a-b),dstMap=new Map(next.map((v,i)=>[v,i]));
  const r={phase:m.phase,states:next.map(i=>m.states[i]),edges:selected.map(([i,c,k])=>[srcMap.get(i),c,dstMap.get(k)])};
  reconstructed.push(r);indices.push({phase:m.phase,indices:next});active=next;
 }
 for(let i=0;i<reconstructed.length;i++){
  const p=reconstructed[i].phase;
  check("full_saved_filter_rows_"+p,eq(reconstructed[i].states,full.stages[i].states));
  check("full_saved_filter_edges_"+p,eq(reconstructed[i].edges,full.stages[i].edges));
  check("full_saved_filter_indices_"+p,eq(indices[i],full.original_indices[i]));
  provenance.push({phase:p,rows:reconstructed[i].states.length,edges:reconstructed[i].edges.length,indices:identity(indices[i].indices),rows_identity:identity(reconstructed[i].states),edges_identity:identity(reconstructed[i].edges)});
 }
 check("full_filtered_other_records",eq(full.allowed_pairs,allowed)&&eq(full.bad_parameter_cases,badCases));
 check("finite_data_phase36_prefix_exact",eq(I.data.stages,full.stages.filter(s=>s.phase<=36)));
 check("finite_data_original_indices_prefix_exact",eq(I.data.original_indices,full.original_indices.filter(s=>s.phase<=36)));
 check("finite_terminal36_no45_filter",I.data.terminal_phase===36&&I.data.phase45_filter_used_in_proof===false);
 check("full37_through45_already_empty",full.stages.filter(s=>s.phase>36).every(s=>s.states.length===0&&s.edges.length===0));
 check("filter_no_new_transition_or_Lean_claim",full.transition_model_calls===0&&full.Lean_invocations===0&&I.data.transition_model_calls===0&&I.data.Lean_invocations===0);
 const counts={states:I.data.stages.reduce((n,s)=>n+s.states.length,0),edges:I.data.stages.reduce((n,s)=>n+s.edges.length,0),initial:I.data.stages[0].states.length,final:I.data.stages.at(-1).states.length};
 check("exact989_rows1642_edges13_seed0_terminal",eq(counts,{states:989,edges:1642,initial:13,final:0})&&eq(counts,I.data.counts)&&eq(counts,full.counts));
 for(let i=0;i<I.data.stages.length;i++){
  const s=I.data.stages[i],w=s.phase<=24?10:s.phase<=28?9:s.phase<=32?8:7;
  check("saved_row_width_"+s.phase,s.states.every(q=>q.length===w));
  check("saved_row_digit_bounds_"+s.phase,s.states.every(q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<19)));
  check("saved_row_unique_"+s.phase,new Set(s.states.map(q=>JSON.stringify(q))).size===s.states.length);
  if(i){
   const previous=I.data.stages[i-1];
   check("saved_edge_coordinates_"+s.phase,s.edges.every(e=>Array.isArray(e)&&e.length===3&&e.every(Number.isInteger)&&e[0]>=0&&e[0]<previous.states.length&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<s.states.length));
   check("saved_unique_source_carry_"+s.phase,new Set(s.edges.map(e=>e[0]+":"+e[1])).size===s.edges.length);
   const module=prefix+"Tree"+s.phase,ds=inspect(module,[prefix+"Guards"],2);
   const line=ds[0].full.trimEnd(),start="def pTree"+s.phase+" : PrefixTree := ";
   check("tree_definition_syntax_"+s.phase,line.startsWith(start));
   const parsed=parseTree(line.slice(start.length));
   check("all_literal_tree_rows_"+s.phase,eq(parsed.rows,s.states));
   check("balanced_tree_"+s.phase,parsed.balances.every(([l,r])=>l===Math.floor((l+r+1)/2)&&r===l+r-l));
   check("full_tree_members_alias_"+s.phase,ds[1].full==="def pAt"+s.phase+" : List (List Nat) := members pTree"+s.phase+"\n");
   trees.push({module,phase:s.phase,rows:s.states.length,width:w,literal_node_count:parsed.balances.length,row_identity:identity(parsed.rows)});
  }
 }
 for(let i=0;i+1<I.data.stages.length;i++){
  const src=I.data.stages[i],dst=I.data.stages[i+1],s=src.phase,module=prefix+"Step"+s;
  const source=i===0?"badSeeds":"pAt"+s,sourceModule=i===0?prefix+"Seeds":prefix+"Tree"+s,target="pTree"+dst.phase,n=Math.ceil(src.states.length/8);
  const ds=inspect(module,[sourceModule,prefix+"Tree"+dst.phase],2*n+1),names=[],all=[];
  for(let j=0;j<n;j++){
   const name="part"+String(j).padStart(3,"0"),def=ds[2*j],thm=ds[2*j+1];
   const match=def.full.match(/^private def (part\d+) : List \(List Nat\) := (\[[^\n]*\])\n$/);
   check("part_literal_syntax_"+s+"_"+j,!!match&&match[1]===name);
   const rows=match?JSON.parse(match[2]):[];
   check("all_saved_part_rows_"+s+"_"+j,eq(rows,src.states.slice(j*8,j*8+8)));
   check("bounded_nonempty_part_"+s+"_"+j,rows.length>=1&&rows.length<=8);
   const claim="private theorem "+name+"_step :\n    treeStepClaim "+s+" "+name+" "+target+" (parameterGuard "+dst.phase+") := by\n  unfold treeStepClaim\n  decide +kernel\n";
   check("complete_part_kernel_claim_"+s+"_"+j,thm.full===claim);
   all.push(...rows);names.push(name);parts.push({phase:s,name,offset:j*8,rows:rows.length,complete_definition:identity(def.full),complete_claim:identity(thm.full)});
  }
  check("full_source_partition_"+s,eq(all,src.states));
  const join=names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,""),proof=names.reduceRight((a,n)=>a?"⟨"+n+"_step c, "+a+"⟩":n+"_step c","");
  const expected="theorem step"+s+" : treeStepClaim "+s+" "+source+" "+target+" (parameterGuard "+dst.phase+") := by\n  have partition : "+source+" = "+join+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+proof+"\n";
  check("complete_typed_public_reconstruction_"+s,ds.at(-1).full===expected);
  check("one_exact_step_print_"+s,eq(byModule[module].text.match(/^#print axioms .+$/gm),["#print axioms step"+s]));
  const record={phase:s,source,target,source_rows:src.states.length,target_rows:dst.states.length,source_width:src.states[0].length,target_width:dst.states[0]?.length??7,partitions:n};
  check("stage_index_exact_"+s,eq(record,I.index.stages[i]));
  stages.push({...record,full_public_type:ds.at(-1).type,full_public_proof:ds.at(-1).body});
 }
 check("all129_parts",parts.length===129&&I.index.parts===129);
 check("all305_finite_declarations",declarations.length===305);
 check("all14_step_claims",stages.length===14);
 check("all14_target_trees",trees.length===14);
 check("finite15_prints",I.index.axiom_prints===15&&I.files.reduce((n,f)=>n+(f.text.match(/^#print axioms /gm)||[]).length,0)===15);
 check("empty36_literal_tree",byModule[prefix+"Tree36"].text.includes("def pTree36 : PrefixTree := (.empty)"));
 check("generator_only_text_construction",!/\bpartialRaw\s*\(|\bpartialEdgeB\s*\(|\beval\s*\(|\bfetch\s*\(|child_process/.test(I.generator.text));
 check("author_filter_only_saved_edges",!/\bpartialRaw\s*\(|\bpartialEdgeB\s*\(|\beval\s*\(|\bfetch\s*\(|child_process/.test(I.filterUtility.text));
 return {schema:"p196-phase36-thirteen-parameters-finite-independent-comparison-v1",status:failures.length?"REVIEW_BLOCKER":"PASS_SOURCE_API_SAVED_DATA_ONLY",check_count:checks.length,checks,failures,
  source_files:I.files.map(f=>({module:f.module,...f.pin,status:"NOT_INVOKED"})),declaration_records:declarations,tree_records:trees,partition_records:parts,stage_records:stages,provenance_records:provenance,
  inputs:{index:I.indexPin,data:I.dataPin,original_parameter_data:I.originalPin,original_suffix_data:I.suffixPin,full_filtered_graph:I.filteredPin,filter_utility:I.filterUtility.pin,generator:I.generator.pin},
  scope:{finite_modules:30,finite_declarations:305,public_kernel_theorems:15,partitions:129,rows:989,saved_edges:1642},source_status:"NOT_INVOKED",
  verification_method:"Complete source text and saved-list/edge-index comparison; only retained edges are selected and remapped. Scalar parameter labels are checked from the fixed source formula. No transition model or Lean evaluation.",
  transition_evaluations:0,Lean_invocations:0,subject_invocations:0,derived_segment_hashes_are_identity_only:true};
}