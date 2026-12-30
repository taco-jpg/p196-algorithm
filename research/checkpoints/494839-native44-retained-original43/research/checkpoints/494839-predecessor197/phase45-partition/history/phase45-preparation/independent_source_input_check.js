function reviewPhase45Preparation(d,H) {
 const checks=[], note=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ref=new Map(d.references.map(x=>[x.pin.git_blob,x]));
 for(const [name,x] of Object.entries(d.docs))note("pin:"+name,samePin(H.pin(x.text),x.pin));
 for(const x of d.references)note("reference:"+x.module,samePin(H.pin(x.text),x.pin));
 const oldA=d.docs.api.value,A=d.docs.api_current.value,I=d.docs.input.value,C=d.docs.components.value,B=d.docs.boundary_current.value,V=d.docs.correction_inverse.value;
 note("fixed_schema",I.schema==="p196-new36-phase45-earlier-one-membership-input-v1");
 note("fixed_scope",I.phase===45&&I.depth===7&&I.query_count===93&&I.provider_count===135);
 note("fixed_lengths",I.query_rows.length===93&&I.provider_rows.length===135);
 note("fixed_limits",eq(I.limits,{wall_ms:10000,query_count:93,provider_count:135,output_utf8_bytes:131072}));
 for(const k of ["input","program","api","source_parser","retained_query","actual_suffix_source"]){
  const key={input:"input",program:"program_current",api:"api_current",source_parser:"parser",retained_query:"query_source",actual_suffix_source:"suffix"}[k];
  note("boundary_pin:"+k,samePin(B[k],d.docs[key].pin));
 }
 note("boundary_inverse_pin",samePin(B.preinvocation_correction,d.docs.correction_inverse.pin));
 note("source_peer_pin",samePin(B.source_peer,d.docs.saved_source_peer.pin));
 const op=V.program_operation,oldP=d.docs.program.text,newP=d.docs.program_current.text;
 note("program_one_region",op.count===1&&oldP.split(op.before).length===2&&newP.split(op.after).length===2);
 note("program_forward",oldP.replace(op.before,op.after)===newP);
 note("program_inverse",newP.replace(op.after,op.before)===oldP);
 note("final_deadline_order",newP.indexOf('throw Error("output limit")')<newP.indexOf('throw Error("final wall limit")')&&newP.indexOf('throw Error("final wall limit")')<newP.indexOf(" return result;"));
 const forward=JSON.parse(d.docs.api.text),back=JSON.parse(d.docs.api_current.text);
 for(let n=0;n<V.api_operations.length;n++){
  const o=V.api_operations[n];
  if("record_index" in o){
   const j=o.record_index;
   note("api_op_before:"+n,eq(forward.records[j],o.before));
   note("api_op_after:"+n,eq(back.records[j],o.after));
   for(const k of ["qualified_name","source","full","start_byte","end_byte","full_pin","role"])note("api_immutable:"+j+":"+k,eq(o.before[k],o.after[k]));
   forward.records[j]=o.after;back.records[j]=o.before;
  }else{
   const f=forward[o.collection].filter(x=>x.source?.git_blob===o.source),b=back[o.collection].filter(x=>x.source?.git_blob===o.source);
   note("api_collection_target:"+n,f.length===1&&b.length===1&&f[0].module===o.before&&b[0].module===o.after);
   f[0].module=o.after;b[0].module=o.before;
  }
 }
 note("api_whole_forward",JSON.stringify(forward,null,2)+"\n"===d.docs.api_current.text);
 note("api_whole_inverse",JSON.stringify(back,null,2)+"\n"===d.docs.api.text);
 note("api_records31",A.records.length===31);
 for(const [n,r] of d.docs.reviewer_api.value.called.entries()){
  const x=ref.get(r.source.git_blob);
  note("api_source:"+n,!!x&&samePin(x.pin,r.source));
  if(!x)continue;
  const at=x.text.indexOf(r.full);
  note("api_full_present:"+n,at>=0&&x.text.indexOf(r.full,at+1)===-1);
  note("api_full_pin:"+n,samePin(H.pin(r.full),r.full_pin));
  note("api_type_body:"+n,r.type+r.separator+r.body===r.full);
  note("api_type_pin:"+n,samePin(H.pin(r.type),r.type_pin));
  note("api_body_pin:"+n,samePin(H.pin(r.body),r.body_pin));
  note("api_byte_interval:"+n,at>=0&&H.pin(x.text.slice(0,at)).bytes===r.start_byte&&H.pin(x.text.slice(0,at+r.full.length)).bytes===r.end_byte);
  note("api_module:"+n,r.module===x.module);
 }
 const order=[
  ["11b9e66b7668514cfe89b4632e1a6e27602c0a90","pTree45",0],
  ["342bc6e85bacbb126aa52d371adee577305f3d58","nTree45",0],
  ["c1bbd86b5fe7310abbaa625b1eb9ba6911477765","rTree45",0],
  ["da782f41b6a70ff34cdd95b6ef3216955a0090bf","aTree45",30],
  ["6a60adffa6ff83416aab3ee2d1c7d08458d61a2b","aTree45",105],
  ["91b2f7cea69aeb0161a33eafb9455f5344ce3570","aTree45",0]
 ];
 const ordered=[];
 for(let j=0;j<order.length;j++){
  const [id,name,count]=order[j],x=C.components.find(x=>x.source.git_blob===id&&x.name===name),s=ref.get(id);
  note("component_descriptor:"+j,!!x&&x.rows.length===count&&samePin(x.source,s.pin));
  note("component_source_span:"+j,s.text.slice(x.declaration.start,x.declaration.end)===x.declaration.full);
  const body=x.declaration.full.slice(x.declaration.full.indexOf(":=")+2);
  const tokens=body.match(/\[(?:\d+(?:,\s*\d+)*)?\]/g)||[];
  const residue=body.replace(/\[(?:\d+(?:,\s*\d+)*)?\]/g,"").replace(/\.node|\.empty|[()\s]/g,"");
  note("component_literal_grammar:"+j,residue===""&&tokens.length===count);
  note("component_node_arity:"+j,(body.match(/\.node/g)||[]).length===count&&(body.match(/\.empty/g)||[]).length===count+1);
  for(let q=0;q<tokens.length;q++){
   const literal=JSON.parse(tokens[q]);
   note("component_literal_copy:"+j+":"+q,eq(literal,x.rows[q]));
   note("component_nat_row:"+j+":"+q,literal.length===7&&literal.every(v=>Number.isInteger(v)&&v>=0&&v<=18));
  }
  note("component_order:"+j,eq(I.component_order[j],{source:x.source,declaration:name,rows:count}));
  ordered.push(...x.rows);
 }
 note("component_table_count",C.components.length===6&&I.component_order.length===6);
 note("provider_flattened_order",eq(ordered,I.provider_rows));
 const qs=d.docs.query_source.text,qd=C.query.declaration;
 note("query_decl_span",qs.slice(qd.start,qd.end)===qd.full);
 note("query_source",samePin(C.query.source,d.docs.query_source.pin)&&samePin(I.query_source,d.docs.query_source.pin));
 const literal=JSON.parse(qd.full.slice(qd.full.indexOf(":=")+2));
 note("query_literal_full",eq(literal,C.query.rows)&&eq(literal,I.query_rows));
 for(let j=0;j<literal.length;j++)note("query_literal_row:"+j,literal[j].length===7&&literal[j].every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&eq(literal[j],I.query_rows[j]));
 const byName=new Map(A.records.map(x=>[x.qualified_name,x]));
 const exactBodies=[
 ["W20ScalarT240.Terminal22Preimage171Earlier.oneTree45",".join Terminal22PersistentThreeColumnFourCut.oneTree45 (.leaf aTree45)"],
 ["W20ScalarT240.Terminal22PersistentThreeColumnFourCut.oneTree45",".join Terminal22PersistentTwoColumnFourCut.oneTree45 (.leaf aTree45)"],
 ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.oneTree45",".join priorTree45 (.leaf aTree45)"],
 ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.priorTree45","Terminal22TenOneFiveEighteenColumn.fTree45"],
 ["W20ScalarT240.Terminal22TenOneFiveEighteenColumn.fTree45",".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree45) (.leaf Terminal22PersistentColumnFiveCut.nTree45)) (.leaf rTree45)"]
 ];
 for(const [name,body]of exactBodies)note("forest_structure:"+name,byName.get(name).body.trim()===body);
 note("member_order_semantics",byName.get("W20ScalarT240.PrefixTreeMembership.members").body.includes("members left ++ [value] ++ members right")&&byName.get("W20ScalarT240.PrefixTreeForest.forestMembers").body.includes("forestMembers a ++ forestMembers b"));
 const pr=d.docs.parser.text;
 note("parser_complete_two_functions",(pr.match(/^function /gm)||[]).length===2);
 note("parser_inorder",pr.includes("const l=tree(),v=row(),r=tree();return [...l,v,...r];"));
 note("parser_trailing_rejected",pr.includes('if(i!==body.length)throw Error("tree trailing "'));
 note("parser_no_eval_or_transition",!/\beval\s*\(|new Function|partialRaw|partialEdge|contains\s*\(/.test(pr));
 note("program_exact_equality",newP.includes("if(row.every((x,i)=>x===other[i]))provider_indices.push(provider_index);"));
 note("program_both_count_assertions",newP.includes("input.query_rows.length!==93")&&newP.includes("input.provider_rows.length!==135"));
 note("program_no_semantic_predicates",!/\bpartialRaw\b|\bpartialEdgeB\b|\bnorm\b|\bcontains\s*\(/.test(newP));
 note("program_ascii_output",newP.includes("output_utf8_bytes")&&I.query_rows.concat(I.provider_rows).every(r=>r.every(Number.isInteger)));
 note("program_no_io_or_side_effect_api",!/\bfetch\s*\(|\btools\.|\bprocess\.|\brequire\s*\(|\bimport\s/.test(newP));
 const suffix=d.docs.suffix.text,own=d.docs.reviewer_api.value.own[0],prior=d.docs.suffix_prior.value;
 note("suffix_own_reconstruction",own.type+own.separator+own.body===own.full&&suffix.includes(own.full));
 note("suffix_one_print",(suffix.match(/^#print axioms /gm)||[]).length===1);
 note("suffix_no_new_axioms",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(suffix));
 note("suffix_scope",own.type.includes("(hw15 : 15≤width)")&&own.type.includes("(h27 :")&&own.type.includes("(h36 :")&&own.type.includes("(hentry : (rows.getD (b+45) []).take 7∈forestMembers oneTree45)")&&own.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)"));
 note("suffix_no_case_or_code_premise",!/\bCaseFacts\b|\bcode\b|\bProviderCertificate\b/.test(own.type));
 const oldSource=ref.get(prior.source.git_blob),pos=oldSource.text.indexOf(prior.block);
 note("prior_block_full",pos>=0&&H.pin(oldSource.text.slice(0,pos)).bytes===prior.byte_begin&&H.pin(oldSource.text.slice(0,pos+prior.block.length)).bytes===prior.byte_end);
 const block=prior.block.slice(0,prior.block.indexOf("  have impossible"));
 note("eight_step_block_exact",suffix.includes(block));
 const depths=[7,7,7,7,6,6,6,6,5],steps=[];
 for(let j=0;j<8;j++){
  const s=45+j,k=depths[j],next=depths[j+1],step=A.records.find(r=>r.qualified_name.endsWith(".oneStep"+s));
  note("suffix_import:"+s,suffix.includes("import P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+s+"\n"));
  note("suffix_call:"+s,suffix.includes("      "+s+" (by decide) "+k+" (by decide) (by omega)\n      oneAt"+s+" oneTree"+(s+1)+" (oneGuard "+(s+1)+") at"+s+" hg"+(s+1)+" oneStep"+s));
  note("suffix_guard:"+s,suffix.includes("have hg"+(s+1)+" : oneGuard "+(s+1)+" ((rows.getD (b+"+(s+1)+") []).take "+next+")=true"));
  note("suffix_depth_bound:"+s,s<=52&&k>0&&k<=15&&next===15-Math.floor(((s+1)-21)/4)-2);
  note("suffix_step_type:"+s,step.type.includes("forestStepClaim "+s+" oneAt"+s+" oneTree"+(s+1)+" (oneGuard "+(s+1)+")"));
  steps.push({source_phase:s,source_depth:k,target_phase:s+1,target_depth:next});
 }
 note("suffix_guard_import",suffix.includes("import P196.W20ScalarT240.ShorterGuardSupport\n"));
 note("suffix_last_definitional_empty",suffix.includes("change (rows.getD (b+53) []).take 5∈([] : List (List Nat)) at at53\n  cases at53")&&byName.get("W20ScalarT240.Terminal22Preimage171Earlier.empty_one_53").body.includes("rfl"));
 return {schema:"p196-phase45-membership-independent-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_INPUT_API_NO_LOOKUP":"FAIL",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_apis:31,reviewer_own:1,reviewer_called:d.docs.reviewer_api.value.called.length,source_texts:d.references.length,query_literals:93,provider_literals:135,suffix_steps:8},checks,steps,invocations:{subject_program:0,subject_parser:0,lookup:0,temporal_transition:0,guard:0,finite_proof:0,Lean:0,host:0},qualification:"Literal copies and source interfaces only. No query-to-provider membership relation has been computed. The eight suffix step sources and their closure remain native pending."};
}
