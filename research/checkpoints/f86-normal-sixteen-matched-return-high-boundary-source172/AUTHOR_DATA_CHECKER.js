function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function expandText(text,templates){
 function atomAt(t,p){while(/\s/.test(t[p]||"")&&p<t.length)p++;const start=p;if(t[p]==="("){let depth=0;do{if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}while(depth&&p<t.length);if(depth)throw Error("Unbalanced term");return{arg:t.slice(start,p),end:p};}const m=t.slice(p).match(/^[A-Za-z_][A-Za-z0-9_'.]*|^[0-9]+/);if(!m)throw Error("Missing atom near "+t.slice(p,p+70));return{arg:m[0],end:p+m[0].length};}
 function one(t,name,def){let out="",at=0,scan=0;for(;;){const ix=t.indexOf(name,scan);if(ix<0)break;const before=t[ix-1]||"",after=t[ix+name.length]||"";if(/[A-Za-z0-9_'.]/.test(before)||/[A-Za-z0-9_'.]/.test(after)){scan=ix+name.length;continue;}let p=ix+name.length;const vals=[];for(const _ of def.args){const a=atomAt(t,p);vals.push(a.arg);p=a.end;}const map=Object.fromEntries(def.args.map((v,j)=>[v,"("+vals[j]+")"]));const body=def.body.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,w=>map[w]??w);out+=t.slice(at,ix)+"("+body+")";at=p;scan=p;}return out+t.slice(at);}
 let t=text;for(const [name,def] of Object.entries(templates))t=one(t,name,def);return t;
}
function verifyHighMatchedBoundaryPacket(files,H) {
 const records=[]; const check=(id,pass,details=null)=>records.push({id,pass:!!pass,details});
 const read=n=>JSON.parse(files[n]);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=(text,x)=>{const f=H.fingerprint(text);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>f[k]===x[k]);};
 function args(t){let out=[],depth=0,start=-1;for(let i=0;i<t.length;i++){if(t[i]==="("){if(depth===0)start=i+1;depth++;}else if(t[i]===")"){depth--;if(depth===0){const g=t.slice(start,i);const m=g.match(/^\s*([A-Za-z0-9_' ]+)\s*:/);if(!m)throw Error("Unparsed binder "+g);out.push(...m[1].trim().split(/\s+/));}}}if(depth!==0)throw Error("Unbalanced telescope");return out;}
 const scope=read("SOURCE_SCOPE.json"),types=read("PUBLIC_TYPES.json"),construction=read("CONSTRUCTION.json"),recipe=read("AUTHOR_DATA_INPUT_RECIPE.json");
 for(const row of recipe.inputs)check("whole_input/"+row.file,typeof files[row.file]==="string"&&fp(files[row.file],row));
 const source=files["source/NormalSixteenMatchedReturnHighBoundary.lean"],audit=files["source/NormalSixteenMatchedReturnHighBoundaryAudit.lean"];
 const sourceDecls=decls(source),auditDecls=decls(audit),parentSource=files["parent/source.lean"],parentAudit=files["parent/FullTypeAudit.lean"];
 const parentDecls=decls(parentSource),parentLiteralDecls=decls(parentAudit);
 const templates=read("LITERAL_TEMPLATES.json"),binding=read("DEPENDENCY_BINDINGS.json"),parent=read("parent/CHECKED_COMPONENT.json");
 check("current_source_identity",fp(source,scope.source));check("current_literal_audit_identity",fp(audit,scope.audit));
 check("source_only_no_new_object",scope.status==="SOURCE_ONLY_UNCOMPILED"&&!scope.compiled&&!scope.native_acceptance&&scope.new_object===null);
 check("no_native_or_finite_exploration",scope.current_native_executions===0&&scope.current_finite_sweeps===0);
 check("no_pool_or_original_admission",!scope.canonical_pool_admission&&!scope.full_original196_endpoint_compiled&&scope.P196==="UNDECIDED");
 check("current_source_claim_exact",same(read("SOURCE_CLAIM.json").task,read("reference/ROOT_CLAIMS172.json").root_cap_sixrows_recurrence_claim_latest.task));
 check("current_source_claim_fence6",scope.current_source_claim.agentNumber===468&&scope.current_source_claim.owner==="bowen"&&scope.current_source_claim.fence===6&&scope.current_source_claim.taskId==="p196-f86-normal-sixteen-upper-four-sixrows-recurrence"&&scope.claim_is_not_native_authority);
 check("exact_single_import",same([...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["NormalSixteenMatchedReturnPositiveNext"]));
 check("exact_public_and_private_declaration_counts",sourceDecls.length===21&&sourceDecls.filter(d=>d.private).length===16&&sourceDecls.filter(d=>!d.private&&d.name!=="HighMatchedBoundary").length===4);
 check("no_new_trust_shortcut",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
 check("four_source_axiom_queries",(source.match(/^#print axioms /gm)||[]).length===4);
 check("four_literal_axiom_queries",(audit.match(/^#print axioms /gm)||[]).length===4);
 check("complete_parent_source_identity",fp(parentSource,binding.parent_checked.source));
 check("complete_parent_audit_identity",fp(parentAudit,binding.parent_checked.audit));
 check("checked_parent_status",parent.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
 check("checked_parent_object",same(parent.object,binding.parent_checked.object));
 check("parent_readback_candidate",read("parent/SOURCE_READBACK.json").candidate.commit===binding.parent_checked.commit);
 check("parent_readback_body_identity",fp(files["parent/SOURCE_READBACK.json"],binding.readback));
 check("parent_costs_unchanged",same(parent.costs,binding.parent_costs)&&same(parent.costs,scope.parent_costs));
 check("parent_failure_cost_not_reset",parent.costs.prior_current_failure_seconds==="24.043558645"&&parent.costs.current_component_total_seconds==="87.721599706"&&parent.costs.parent_total_separate_seconds==="101.344612126");
 const inputs=read("parent/INPUT_BINDINGS.json");
 check("retained68_parent_inputs",inputs.objects.length===68);
 check("sole_new_direct_parent_input",!inputs.objects.some(x=>x.module==="NormalSixteenMatchedReturnPositiveNext")&&binding.input_cone.expected_project_input_objects===69);
 check("five_private_copies",construction.copied_helpers.length===5);
 for(const copy of construction.copied_helpers){
  check("copy_current/"+copy.name,source.slice(copy.source_start,copy.source_start+copy.character_length)===copy.text&&fp(copy.text,copy));
  check("copy_parent/"+copy.name,parentSource.slice(copy.parent_start,copy.parent_start+copy.character_length)===copy.text);
  check("copy_unique/"+copy.name,source.split(copy.text).length===2&&parentSource.split(copy.text).length===2);
 }
 check("eleven_new_private_bodies",construction.new_private_helpers.length===11);
 for(const item of construction.new_private_helpers){const d=sourceDecls.find(x=>x.name===item.name);check("new_private_body/"+item.name,!!d&&d.header===item.complete_header&&d.proof===item.complete_proof&&d.block===item.complete_block&&fp(d.block,item));}
 check("exact_new_definition",source.includes(construction.definition.text)&&decls(construction.definition.text)[0].proof.trim()===templates.HighMatchedBoundary.body);
 const expectedArity=[20,10,24,51];
 for(let i=0;i<types.public_interfaces.length;i++){
  const item=types.public_interfaces[i],s=sourceDecls.find(x=>x.name===item.name),a=auditDecls.find(x=>x.name==="literal_"+item.name);
  check("complete_source_header/"+item.name,!!s&&s.header.trimEnd()===item.complete_source_type);
  check("complete_literal_header/"+item.name,!!a&&a.header.trimEnd()===item.complete_literal_type);
  check("argument_order_and_arity/"+item.name,!!s&&!!a&&same(args(s.telescope),item.args)&&same(args(a.telescope),item.args)&&item.arity===expectedArity[i]&&item.args.length===expectedArity[i]);
  const body=construction.public_proofs.find(x=>x.name===item.name);
  check("complete_public_proof/"+item.name,!!s&&s.proof===body.complete_proof&&fp(s.block,body));
  check("literal_application_args/"+item.name,a.proof.includes(item.name+" "+item.args.join(" ")));
  if(i<3)check("generic_full_literal_expansion/"+item.name,expandText(item.complete_source_type,templates).replace("theorem "+item.name,"theorem literal_"+item.name)===item.complete_literal_type);
 }
 check("exact_public_arities",same(types.public_interfaces.map(x=>x.arity),expectedArity));
 const current=sourceDecls.find(x=>x.name===types.public_interfaces[3].name),old=parentDecls.filter(x=>!x.private).at(-1),currentAudit=auditDecls.at(-1),oldAudit=parentLiteralDecls.at(-1);
 check("actual51_source_telescope_byte_exact",current.telescope===old.telescope);
 check("actual51_literal_telescope_byte_exact",currentAudit.telescope===oldAudit.telescope);
 check("whole_parent_source_result_byte_exact",current.type.startsWith("("+old.type+")"));
 check("whole_parent_literal_result_byte_exact",currentAudit.type.startsWith("("+oldAudit.type+")"));
 const suffix=current.type.slice(old.type.length+2);
 check("new_actual_literal_suffix_exact",currentAudit.type==="("+oldAudit.type+")"+expandText(suffix,templates));
 check("same_selected_history_no_second_descent",current.proof.includes("obtain ⟨j,base,after,returned,next,run,later⟩ := previous.2")&&current.proof.includes("⟨j,base,after,returned,next,boundary.1,boundary.2,run,later⟩"));
 check("full_parent_proof_retained_as_result",current.proof.includes("refine ⟨previous,?_⟩"));
 check("exact_eight_guards",current.proof.includes("intro q30 u31 q32 u33 q34 q35 u37 u39"));
 check("source_only_no_new_width_argument",!args(current.telescope).some(x=>/room|bound|extra/i.test(x))&&args(current.telescope).length===51);
 check("next_positive_parent_applied",sourceDecls.find(x=>x.name==="same_matched_return_excludes_eleven").proof.includes("same_matched_return_next_base_positive"));
 check("q11_two_bounds_present",sourceDecls.find(x=>x.name==="same_matched_return_excludes_eleven").proof.includes("eleven_next_scalar")&&sourceDecls.find(x=>x.name==="same_matched_return_excludes_eleven").proof.includes("predecessor_one_next_scalar"));
 check("q14_five_ports_encoded",templates.HighMatchedBoundary.body.includes("nextBase ≤ 6 ∧ nextBase ≠ 2"));
 check("q15_three_ports_encoded",templates.HighMatchedBoundary.body.includes("nextBase = 6 ∧ U (i + 1) = 9 ∧ P (i + 1) = 8")&&templates.HighMatchedBoundary.body.includes("nextBase = 7 ∧ U (i + 1) = 10 ∧ P (i + 1) = 9")&&templates.HighMatchedBoundary.body.includes("nextBase = 7 ∧ U (i + 1) = 11 ∧ P (i + 1) = 9"));
 check("next_q_low1_retained",templates.HighMatchedBoundary.body.includes("carry (Q U L) (i + 1) = 1"));
 check("free_future_cut_in_formula",templates.HighMatchedBoundary.body.includes("carry (nextColumns (Q U L) L) ((L + 1) - (i + 1))")&&templates.HighMatchedBoundary.body.includes("carry (Q U L) (L - (i + 1))"));
 const history=read("history/PRENATIVE_DRAFT_CORRECTIONS.json"),correction=history.corrections[1];
 check("all_draft_corrections_unexecuted",history.all_unexecuted&&history.native_executions===0&&history.first_native_status==="NOT_AUTHORIZED");
 check("audit_argument_preimage_retained",fp(files["history/AUDIT_ARGUMENT_PREIMAGE.lean.txt"],history.corrections[0].before));
 check("source_telescope_preimage_retained",fp(files["history/SOURCE_TELESCOPE_PREIMAGE.lean.txt"],correction.source_before));
 check("audit_telescope_preimage_retained",fp(files["history/AUDIT_TELESCOPE_PREIMAGE.lean.txt"],correction.audit_before));
 check("source_separator_full_inverse",source.replace(correction.source_replacement.after,correction.source_replacement.before)===files["history/SOURCE_TELESCOPE_PREIMAGE.lean.txt"]);
 check("audit_separator_full_inverse",audit.replace(correction.audit_replacement.after,correction.audit_replacement.before)===files["history/AUDIT_TELESCOPE_PREIMAGE.lean.txt"]);
 const failed=records.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_CURRENT_SOURCE_DATA":"PASS_CURRENT_SOURCE_DATA_UNCOMPILED",check_count:records.length,passed:records.length-failed.length,failed:failed.length,records,scope:"Pure current source/interface/copy/binding checks. No Lean, source-author historical suite, finite sweep, or native verification.",native_executions:0,compiled:false};
}
