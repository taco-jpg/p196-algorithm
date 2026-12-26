function auditPhase36SplitFinite(I,H){
 const checks=[],failures=[],trees=[],stages=[],declarations=[],parts=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,ok,detail)=>{const r={name,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)failures.push(name);};
 const identity=x=>{const p=H.pin(typeof x==="string"?x:JSON.stringify(x)+"\n");return {bytes:p.bytes,sha256:p.sha256};};
 const ns="W20ScalarT240.Terminal31N12Phase36Split",prefix="P196.W20ScalarT240.Terminal31N12Phase36Split";
 function parseTree(s){
   let pos=0;const balances=[];
   const ws=()=>{while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;};
   function term(){
     ws();if(s[pos]==="("){pos++;const v=term();ws();if(s[pos++]!==")")throw Error("tree closing parenthesis");return v;}
     if(s.startsWith(".empty",pos)){pos+=6;return [];}
     if(!s.startsWith(".node",pos))throw Error("tree constructor "+s.slice(pos,pos+30));
     pos+=5;const left=term();ws();if(s[pos]!=="[")throw Error("tree row");
     const end=s.indexOf("]",pos);if(end<0)throw Error("row close");
     const q=JSON.parse(s.slice(pos,end+1));pos=end+1;
     if(!Array.isArray(q)||!q.every(Number.isInteger))throw Error("nonliteral row");
     const right=term();balances.push({left:left.length,right:right.length,total:left.length+1+right.length});
     return left.concat([q],right);
   }
   const rows=term();ws();if(pos!==s.length)throw Error("tree trailing "+s.slice(pos,pos+20));
   return {rows,balances};
 }
 function treeDef(text,name){const line=text.split("\n").find(x=>x.startsWith("def "+name+" : PrefixTree := "));if(!line)throw Error(name);return parseTree(line.slice(("def "+name+" : PrefixTree := ").length));}
 function declarationList(text){
   const starts=[...text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)];
   return starts.map((m,i)=>{
     let end=i+1<starts.length?starts[i+1].index:text.length;
     const tail=text.slice(m.index,end),mark=tail.search(/^#print axioms |^end /m);if(mark>=0)end=m.index+mark;
     const full=text.slice(m.index,end).trimEnd()+"\n",split=full.indexOf(" :=");
     if(split<0)throw Error("declaration assignment "+m[1]);
     return {name:m[1],full,type:full.slice(0,split),body:full.slice(split+3)};
   });
 }
 const byModule=Object.fromEntries(I.files.map(f=>[f.module,f]));
 check("exact_30_owned_modules",I.files.length===30&&new Set(I.files.map(f=>f.module)).size===30);
 const header=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n";
 const footer="\nend "+ns+"\n";
 function inspectFile(module,expectedImports,expectedDeclarations){
   const f=byModule[module];check("present_"+module,!!f);if(!f)return [];
   check("full_pin_"+module,eq(H.pin(f.text),f.pin));
   const row=I.index.files.find(x=>x.module===module);
   check("index_pin_"+module,!!row&&row.git_blob===f.pin.git_blob&&row.bytes===f.pin.bytes&&row.sha256===f.pin.sha256);
   check("not_invoked_"+module,row.status==="NOT_INVOKED");
   check("exact_header_"+module,f.text.startsWith(header(expectedImports)));
   check("exact_footer_"+module,f.text.endsWith(footer));
   check("no_kernel_bypass_"+module,!/^\s*(axiom|unsafe|opaque)\b|native_decide|\bsorry\b|\badmit\b|skipKernel|set_option\s+debug\./m.test(f.text));
   const ds=declarationList(f.text);check("decl_count_"+module,ds.length===expectedDeclarations);
   for(const d of ds)declarations.push({module,name:d.name,complete:identity(d.full),type:identity(d.type),body:identity(d.body)});
   return ds;
 }
 const gd=inspectFile(prefix+"Guards",["P196.W20ScalarT240.PrefixTreeMembership","P196.W20ScalarT240.HeadDomains","P196.W20ScalarT240.Terminal53Finite"],1);
 check("split_guard_full_definition",gd[0]?.full==='def splitGuard (s : Nat) (q : List Nat) : Bool :=\n  decide (headDigit q ∈ headDomain s) &&\n    (if s = 45 then decide (q.take 4 ∈ Terminal53.terminalDomain 45) else true)\n');
 const sd=inspectFile(prefix+"Seed",[prefix+"EarlyTree36"],1);
 check("late_seed_only_bad_fifth_filter",sd[0]?.full==='def lateSeeds : List (List Nat) :=\n  earlyAt36.filter (fun q => decide (q.getD 4 0 ≠ 13 ∧ q.getD 4 0 ≠ 15))\n');
 const at31=treeDef(I.originalAt31.text,"tree31");
 check("original_at31_full_pin",eq(H.pin(I.originalAt31.text),I.originalAt31.pin));
 check("original_at31_is_members",I.originalAt31.text.includes("def at31 : List (List Nat) := members tree31"));
 check("original_at31_all_106_rows_exact",eq(at31.rows,I.data.early[0].states));
 check("early_phases",eq(I.data.early.map(x=>x.phase),[31,32,33,34,35,36]));
 check("late_phases",eq(I.data.late_bad_fifth.map(x=>x.phase),[36,37,38,39,40,41,42,43,44,45]));
 check("early_saved_unrestricted_prefix_exact",eq(I.data.early,I.data.all_unrestricted_stages.slice(0,6)));
 const bad=I.data.early.at(-1).states.filter(q=>q[4]!==13&&q[4]!==15);
 check("late_473_seed_rows_exact_filter",bad.length===473&&eq(bad,I.data.late_bad_fifth[0].states));
 check("late_initial_has_no_edges",I.data.late_bad_fifth[0].edges.length===0);
 const unrestricted=Object.fromEntries(I.data.all_unrestricted_stages.map(x=>[x.phase,x]));
 let priorMap=new Map(unrestricted[36].states.map((q,i)=>[JSON.stringify(q),i]));
 let activeOriginal=new Map(I.data.late_bad_fifth[0].states.map((q,i)=>[priorMap.get(JSON.stringify(q)),i]));
 for(const [i,stage]of I.data.late_bad_fifth.entries()){
   if(!i)continue;
   const original=unrestricted[stage.phase],edgeSubset=original.edges.filter(e=>activeOriginal.has(e[0]));
   const targetIds=new Set(edgeSubset.map(e=>e[2]));
   const targetRows=original.states.filter((q,j)=>targetIds.has(j));
   const targetMap=new Map();let k=0;for(let j=0;j<original.states.length;j++)if(targetIds.has(j))targetMap.set(j,k++);
   const remapped=edgeSubset.map(e=>[activeOriginal.get(e[0]),e[1],targetMap.get(e[2])]);
   check("saved_edge_filter_rows_"+stage.phase,eq(targetRows,stage.states));
   check("saved_edge_filter_edges_"+stage.phase,eq(remapped,stage.edges));
   activeOriginal=targetMap;
 }
 for(const [tag,all]of [["early",I.data.early],["late",I.data.late_bad_fifth]]){
   const cap=tag[0].toUpperCase()+tag.slice(1);
   for(const [i,st]of all.entries()){
     const expectedWidth=tag==="early"?(st.phase<=32?8:7):(st.phase<=36?7:st.phase<=40?6:st.phase<=44?5:4);
     check("saved_width_"+tag+st.phase,st.states.every(q=>q.length===expectedWidth));
     check("saved_digit_domain_"+tag+st.phase,st.states.every(q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<19)));
     check("saved_rows_unique_"+tag+st.phase,new Set(st.states.map(q=>JSON.stringify(q))).size===st.states.length);
     if(i){
       const prev=all[i-1];
       check("saved_edge_coordinates_"+tag+st.phase,st.edges.every(e=>Array.isArray(e)&&e.length===3&&e.every(Number.isInteger)&&e[0]>=0&&e[0]<prev.states.length&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<st.states.length));
       check("saved_edges_unique_source_carry_"+tag+st.phase,new Set(st.edges.map(e=>e[0]+":"+e[1])).size===st.edges.length);
       const module=prefix+cap+"Tree"+st.phase,name=tag+"Tree"+st.phase;
       const ds=inspectFile(module,[prefix+"Guards"],2),parsed=treeDef(byModule[module].text,name);
       check("all_tree_rows_exact_"+tag+st.phase,eq(parsed.rows,st.states));
       check("balanced_literal_tree_"+tag+st.phase,parsed.balances.every(x=>x.left===Math.floor(x.total/2)&&x.right===x.total-1-x.left));
       check("membership_definition_"+tag+st.phase,ds[1]?.full==="def "+tag+"At"+st.phase+" : List (List Nat) := members "+name+"\n");
       trees.push({module,phase:st.phase,kind:tag,rows:st.states.length,width:expectedWidth,row_identity:identity(parsed.rows),literal_tree_node_count:parsed.balances.length});
     }
   }
   for(let i=0;i+1<all.length;i++){
     const src=all[i],dst=all[i+1],s=src.phase,module=prefix+cap+"Step"+s;
     const sourceName=i===0?(tag==="early"?"Terminal27N12Phase31Support.at31":"lateSeeds"):tag+"At"+s;
     const sourceModule=i===0?(tag==="early"?"P196.W20ScalarT240.Terminal27N12Phase31Support":prefix+"Seed"):prefix+cap+"Tree"+s;
     const target=tag+"Tree"+dst.phase,n=Math.ceil(src.states.length/8);
     const ds=inspectFile(module,[sourceModule,prefix+cap+"Tree"+dst.phase],2*n+1);
     const partNames=[],parsedRows=[];
     for(let j=0;j<n;j++){
       const name="part"+String(j).padStart(3,"0"),d=ds[2*j],proof=ds[2*j+1],match=d?.full.match(/^private def (part\d+) : List \(List Nat\) := (\[[^\n]*\])\n$/);
       check("literal_partition_syntax_"+module+"_"+j,!!match&&match[1]===name);
       const rows=match?JSON.parse(match[2]):[];
       check("literal_partition_exact_"+module+"_"+j,eq(rows,src.states.slice(8*j,8*j+8)));
       check("partition_bound_"+module+"_"+j,rows.length>0&&rows.length<=8);
       const expectedProof="private theorem "+name+"_step :\n    treeStepClaim "+s+" "+name+" "+target+" (splitGuard "+dst.phase+") := by\n  unfold treeStepClaim\n  decide +kernel\n";
       check("whole_kernel_obligation_"+module+"_"+j,proof?.full===expectedProof);
       parsedRows.push(...rows);partNames.push(name);
       parts.push({module,name,offset:j*8,rows:rows.length,complete_definition:identity(d.full),complete_theorem:identity(proof.full)});
     }
     check("full_partition_concatenation_"+module,eq(parsedRows,src.states));
     const join=partNames.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,"");
     const chain=partNames.reduceRight((a,n)=>a?"⟨"+n+"_step c, "+a+"⟩":n+"_step c","");
     const theorem=tag+"Step"+s;
     const expected="theorem "+theorem+" : treeStepClaim "+s+" "+sourceName+" "+target+" (splitGuard "+dst.phase+") := by\n  have partition : "+sourceName+" = "+join+" := by rfl\n  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n  exact "+chain+"\n";
     check("complete_public_reconstruction_"+module,ds.at(-1)?.full===expected);
     check("one_exact_public_axiom_print_"+module,eq(byModule[module].text.match(/^#print axioms .+$/gm),["#print axioms "+theorem]));
     const record={kind:tag,phase:s,source:sourceName,target,source_rows:src.states.length,target_rows:dst.states.length,source_width:src.states[0].length,target_width:dst.states[0]?.length??4,partitions:n,theorem};
     check("stage_metadata_"+module,eq(record,I.index.stages.find(x=>x.kind===tag&&x.phase===s)));
     stages.push({...record,full_public_type:ds.at(-1)?.type,full_public_proof:ds.at(-1)?.body});
   }
 }
 check("all_919_partitions",parts.length===919);
 check("all_1882_declarations",declarations.length===1882);
 check("all_14_public_steps",stages.length===14);
 check("all_14_literal_target_trees",trees.length===14);
 check("late45_empty_literal",byModule[prefix+"LateTree45"].text.includes("def lateTree45 : PrefixTree := (.empty)"));
 check("late45_empty_saved_rows",I.data.late_bad_fifth.at(-1).states.length===0);
 check("no_post45_imported_guard_or_data",I.files.every(f=>!f.text.includes("backward")&&!f.text.includes("retained23")&&!f.text.includes("retained9")));
 check("generator_is_text_construction_only",!/\bpartialRaw\s*\(|\bpartialEdgeB\s*\(|eval\s*\(|child_process|fetch\s*\(/.test(I.generator.text));
 return{schema:"p196-phase36-split-finite-independent-comparison-v1",status:failures.length?"REVIEW_BLOCKER":"PASS_SOURCE_API_SAVED_DATA_ONLY",checks,check_count:checks.length,failures,tree_records:trees,stage_records:stages,partition_records:parts,declaration_records:declarations,inputs:{index:I.indexPin,data:I.dataPin,original_at31:I.originalAt31.pin,generator:I.generator.pin,tree_api:I.treeApi.pin},source_status:"NOT_INVOKED",transition_evaluations:0,model_evaluations:0,Lean_invocations:0,saved_edge_filter_verification_only:true,derived_segment_hashes_are_identity_only:true};
}
