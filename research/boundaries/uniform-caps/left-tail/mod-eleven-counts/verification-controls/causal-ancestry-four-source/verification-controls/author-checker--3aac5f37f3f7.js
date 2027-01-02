function checkCausalFourCore(x,H){
 const checks=[],canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),ok=(v,n)=>checks.push({check:n,pass:!!v});
 const fn=(s,n)=>{const b=s.indexOf("\ndef "+n+"("),d=s.indexOf("\ndef ",b+2),e=s.indexOf('\nif __name__ == "__main__":',b+2);if(b<0)throw Error(n);return s.slice(b,d>=0?d:e>=0?e:s.length);};
 const jc=(s,n)=>{const m=n+" = json.loads(r'''",b=s.indexOf(m),e=s.indexOf("''')",b+m.length);if(b<0)throw Error(n);return JSON.parse(s.slice(b+m.length,e));};
 const {a,base,history,oldP,historyP,M,B,mod11Texts,oldComment}=x,C=a.catalog,P=a.providers,code=a.built.code,D=a.delta;
 ok(eq(H(base),D.base),"complete base identity");ok(eq(H(code),D.current),"complete current identity");ok(eq(H(history),D.accepted_mod11_history_basis),"complete history basis");
 let t=base;for(const[i,s]of D.spans.entries()){ok(t.slice(s.offset,s.offset+s.old.length)===s.old,"forward span "+i);t=t.slice(0,s.offset)+s.new+t.slice(s.offset+s.old.length);}ok(t===code,"forward result");
 t=code;for(const[i,s]of [...D.spans].reverse().entries()){ok(t.slice(s.offset,s.offset+s.new.length)===s.new,"inverse span "+i);t=t.slice(0,s.offset)+s.old+t.slice(s.offset+s.new.length);}ok(t===base,"inverse result");
 const defs=s=>[...s.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]),bn=defs(base),cn=defs(code),adapted=["validate_legacy_copy_catalog","hydrate_providers","preflight","preserve_initial_context","upload_package","root_file_creation_authority","await_root_bindings","main"];
 for(const n of bn){if(n==="validate_accepted_factor")ok(!cn.includes(n),"removed carry helper");else{ok(cn.includes(n),"retained function "+n);if(!adapted.includes(n))ok(fn(base,n)===fn(code,n),"literal function "+n);}}
 ok(cn.length===bn.length+1,"complete function partition");for(const n of adapted)ok(fn(base,n)!==fn(code,n),"scope function "+n);
 const cls=s=>[...s.matchAll(/^class (\w+)[^\n]*\n(?:(?!^(?:def |class )).*\n)*/gm)].map(m=>m[0]);ok(eq(cls(base),cls(code)),"literal classes");
 ok(fn(code,"validate_history_original_pass")===fn(history,"validate_history_original_pass"),"literal complete history helper");ok(H(fn(code,"validate_history_original_pass").slice(1)).git_blob==="6d8476a7cb5105012ae5d0979d486b47bb96318b","standalone history helper exact hash");
 let mod=fn(code,"validate_mod11_original_pass"),start=mod.indexOf("    if (len(MOD11_ORIGINAL_PROVIDER_SPECS)"),end=mod.indexOf("    policy = MOD11_COPY_POLICY",start);
 ok(start>=0&&end>start,"bounded historical-current mod11 join");const join=mod.slice(start,end);ok(join.includes('("module", "source", "object", "imports", "transport")')&&join.includes("for row in PROVIDER_SPECS[:2]")&&join.includes("len(PROVIDER_SPECS) != 10"),"exact historical projection fields");
 mod=(mod.slice(0,start)+mod.slice(end)).replaceAll("MOD11_ORIGINAL_PROVIDER_SPECS","PROVIDER_SPECS").replaceAll("MOD11_ORIGINAL_COPY_AUTHORITIES","COPY_AUTHORITIES");ok(mod===fn(history,"validate_mod11_original_pass"),"all original mod11 predicates literal");
 const ten=jc(code,"PROVIDER_SPECS"),two=jc(code,"MOD11_ORIGINAL_PROVIDER_SPECS"),policy=jc(code,"MOD11_COPY_POLICY");
 ok(eq(ten,oldP.accepted_pairs)&&ten.length===10,"literal canonical ten rows");ok(eq(two,jc(history,"PROVIDER_SPECS")),"literal historical two rows");ok(eq(jc(code,"MOD11_ORIGINAL_COPY_AUTHORITIES"),jc(history,"COPY_AUTHORITIES")),"literal historical authorities");
 for(let i=0;i<2;i++)for(const k of["module","source","object","imports","transport"])ok(eq(ten[i][k],two[i][k]),"current-historical join "+i+"/"+k);
 for(const k of["canonical_provider_records","original_first_eight_qualified_receipts","runtime","authorities"])ok(eq(P[k],oldP[k]),"literal prior provider field "+k);
 ok(eq(P.compiled_proof_providers,historyP.compiled_proof_providers),"literal two compiled rows");ok(eq(P.accepted_history_evidence,historyP.accepted_history_evidence),"literal five history texts");
 ok(eq(policy,jc(history,"MOD11_COPY_POLICY")),"literal mod11 policy");for(const[k,p]of Object.entries(policy.pins))ok(eq(H(mod11Texts[k]),p),"whole mod11 evidence "+k);
 const oldNativeP=JSON.parse(mod11Texts.original_provider_catalog);ok(oldNativeP.count===2&&eq(oldNativeP.accepted_pairs,two)&&eq(oldNativeP.authorities,jc(code,"MOD11_ORIGINAL_COPY_AUTHORITIES")),"actual original count2 authority");ok(eq(oldNativeP.runtime,P.runtime),"actual original runtime join");
 for(const[k,v]of Object.entries(P.accepted_history_evidence))ok(eq(H(v.full_text),v.identity)&&eq(v.identity,P.accepted_history_evidence_pins[k]),"whole history evidence "+k);
 const rows=[...P.accepted_pairs,...P.compiled_proof_providers],available=new Map(),copyEdges=[];
 ok(P.count===12&&rows.length===12&&P.accepted_pairs.length===10&&P.compiled_proof_providers.length===2&&P.native_inline_providers.length===0&&P.donors.length===0,"exact12 provider cardinalities");
 for(const[i,p]of rows.entries()){ok(!available.has(p.module),"unique copied module "+i);for(const d of p.imports)if(d.startsWith("P196.")){ok(available.has(d),"copied earlier dependency "+i+"/"+d);copyEdges.push({module:p.module,dependency:d});}available.set(p.module,p);}
 ok(eq(copyEdges,P.project_edges)&&copyEdges.length===13,"all copied project edges");ok(eq(rows.map(r=>r.module),P.topological_order),"copy topology");
 const selected=new Map(),edges=[],specs=jc(code,"TARGET_SPECS");let audits=0;
 for(const[i,s]of C.sources.entries()){
  ok(eq(H(s.full_source_utf8),s.source_identity),"full source "+i);ok(eq(H(s.imported_audit_source_utf8),s.imported_audit_source_identity),"full imported audit "+i);
  const auditLines=["import "+s.module,""];
  for(const binding of s.audit_bindings){if(binding.declaration_visibility!=="public"||s.imported_type_check_names.includes(binding.user_qualified_name))throw Error("Unexpected imported audit form");auditLines.push("#print axioms "+binding.user_qualified_name,"");}
  ok(auditLines.join("\n")===s.imported_audit_source_utf8,"exact inherited build_imported_audit template "+i);
  ok(eq([...s.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),s.imports),"literal imports "+i);
  ok(eq(specs[i],{module:s.module,source:s.source_identity,imports:s.imports,audits:s.exact_ordered_audit_names,type_checks:s.imported_type_check_names,verification_scope:s.verification_scope,proof_claim:s.proof_claim,predecessor:s.predecessor}),"exact target contract "+i);
  ok(s.source_review.status.includes("CLOSED")&&!!s.source_review.PEER.git_blob,"closed current source peer "+i);
  ok(s.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&s.native_entries_at_preparation===0&&s.full_topological_sequence===i+1&&s.original_catalog_sequence===null,"fresh source policy "+i);
  for(const d of s.imports)if(d.startsWith("P196.")){ok(available.has(d),"selected earlier import "+i+"/"+d);if(selected.has(d)){const p=selected.get(d);edges.push({consumer_index:i+1,provider_index:p.index,module:d,source:p.source,required_status:"REQUIRE_FULL_PASS"});}}
  const dirs=[...s.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(m=>m[1]);ok(eq(dirs,s.literal_audit_directives)&&dirs.length===[17,22,6,6][i],"ordered inline directives "+i);
  ok(s.expected_audit_count===dirs.length&&s.expected_imported_audit_count===dirs.length&&eq(s.exact_ordered_audit_names,s.exact_ordered_imported_audit_names),"exact audit counts "+i);ok(s.imported_api_bindings.length===0&&s.imported_type_check_names.length===0,"no imported type additions "+i);
  for(const[j,b]of s.audit_bindings.entries())ok(b.declaration_visibility==="public","public audit "+i+"/"+j);
  ok(!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(s.full_source_utf8),"literal scanner pass "+i);ok(!/^\s*#(?:eval|reduce|check)\b/m.test(s.full_source_utf8),"no unplanned commands "+i);
  ok(!M.excluded_prior_source_ids.includes(s.source_identity.git_blob)&&!M.never_enter_source_ids.includes(s.source_identity.git_blob)&&!M.legacy_unknown_source_ids.includes(s.source_identity.git_blob),"selected source outside protected history "+i);
  audits+=dirs.length;available.set(s.module,s);selected.set(s.module,{index:i+1,source:s.source_identity});
 }
 ok(C.sources[0].full_source_utf8===oldComment.replace("do admit this exact alias","do allow this exact alias"),"single comment-only amendment");ok(M.excluded_prior_source_ids.includes("cec139129bd249c277312632f7dc9a6589dd71ab"),"unentered predecessor preserved");ok(audits===51,"exact51 audit vector");
 ok(eq(edges,C.selected_target_dependencies)&&eq(edges,a.graph.selected_edges)&&eq(edges,M.source_selection.selected_target_dependencies),"all selected edges");ok(eq(a.graph.closure_by_target.map(v=>v.prerequisite_count),[12,13,14,15])&&a.graph.required_copied_count===12&&a.graph.retained_unused===0,"exact minimal closure");
 ok(M.source_selection.source_count===4&&M.provider_policy.count===12&&M.root_binding_details.source_binding_count===4&&M.root_binding_details.source_binding_exact_field_count===31,"current scope counts");
 ok(fn(code,"preflight").includes("len(TARGETS) != 4 or len(TARGET_SPECS) != 4")&&fn(code,"await_root_bindings").includes("len(INITIAL_PROVIDER_MODULES) != 12")&&fn(code,"root_file_creation_authority").includes("if len(ids) > 4"),"all live cardinality changes");
 ok(eq(M.limits,x.baseM.limits)&&eq(M.runtime,x.baseM.runtime)&&eq(M.checker,x.baseM.checker)&&eq(M.allowed_axioms,x.baseM.allowed_axioms),"unchanged limits and verifier contract");
 ok(B.immutable_GETs.total===50&&B.normal_all_PASS_GETs===86&&B.conservative_all_entered_GETs===203,"finite GET model");ok(B.outcome_masks.length===16&&B.stage_patterns.length===256&&B.cutoff_prefixes.length===5,"all finite schedules");
 for(const v of [...B.outcome_masks,...B.stage_patterns]){for(let i=1;i<4;i++)ok(!v.entered[i]||v.effective_status[i-1]==="FULL_PASS","dependency schedule "+(v.mask??v.pattern)+"/"+i);ok(v.controller_artifacts<=11&&v.conservative_GETs<=203,"schedule finite caps "+(v.mask??v.pattern));}
 return{schema:"ORIGINAL196_CAUSAL_FOUR_AUTHOR_CHECKS_V1",status:checks.every(c=>c.pass)?"ALL_STATIC_CHECKS_PASS":"STATIC_CHECK_FAILURES",comparison_count:checks.length,checks,partition:{base_functions:bn.length,current_functions:cn.length,literal:53,adapted,removed:["validate_accepted_factor"],added:["validate_mod11_original_pass","validate_history_original_pass"]},native_processes:0,Python_executions:0,source_claims:0,ref_mutations:0};
}
