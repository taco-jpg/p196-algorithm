"use strict";
function reviewRecoveredParser(I,H){
 const checks=[],put=(group,name,p)=>checks.push({group,name,pass:p===true});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),count=(s,x)=>s.split(x).length-1;
 const R=Object.fromEntries(I.references.map(r=>[r.id,r])),T=Object.fromEntries(I.references.map(r=>[r.id,r.text])),J=id=>JSON.parse(T[id]);
 for(const r of I.references)put("reference",r.id,eq(H(r.text),pin(r))&&typeof r.url==="string"&&(r.kind==="ordinary_git_metadata"?r.url.startsWith("https://api.github.com/repos/taco-jpg/p196-algorithm/"):/^[0-9a-f]{40}$/.test(r.commit)&&r.url.includes("/"+r.commit+"/"+r.path)));
 put("reference","complete_unique_references",Object.keys(R).length===I.reference_count&&I.reference_count===61&&I.reference_bytes===I.references.reduce((n,r)=>n+r.bytes,0));
 const P=T["parser/native_transcript_parser.cjs"],S=J("parser/STATIC_INPUTS.json"),B=J("baseline_static"),D=J("parser/PROGRAM_DELTA.json"),A=J("parser/AUTHOR_REVIEW.json"),G=J("baseline_review"),C=J("scope"),V=J("types"),U=J("union"),K=J("runtime_contract"),SB=J("runtime_binding");
 const PC=J("parser_commit"),PR=J("parser_root_tree"),PE=J("parser_research_tree"),PT=J("parser_checkpoints_tree"),PS=J("parser_subtree"),NC=J("runtime_commit"),NT=J("runtime_subtree"),F=J("parser_author_final"),AR=J("author/PUBLICATION_READBACK.json");
 const edge=(a,k,b)=>a.tree.some(x=>x.path===k&&x.type==="tree"&&x.sha===b.sha);
 put("authority","parser_current",PC.sha===I.reviewed_core&&PC.sha==="d84b9de05a0011d6d9d7dc1f219fe4dffea0e44d"&&PC.tree.sha===PR.sha&&PR.sha==="6589333bedf57c3740ab55cc796563e321860083");
 put("authority","actual_two_parents",eq(PC.parents.map(x=>x.sha),["4fdb22054cf7de8470f16b22ef35547688d41ffd","c20a3f0b054eef2dd9168bdfdb38f1ece4747f19"]));
 put("authority","research_edge",edge(PR,"research",PE));put("authority","checkpoints_edge",edge(PE,"checkpoints",PT));put("authority","parser_edge",edge(PT,I.source_prefix.split("/").pop(),PS));
 put("authority","complete_parser_tree",PS.sha==="bd0ef9b55be4eb6f7bdb40a75cf8f0cd4f27b3a2"&&PS.truncated===false&&PS.tree.length===9);
 for(const l of PS.tree){const r=R["parser/"+l.path];put("authority","current_leaf:"+l.path,r&&l.sha===r.git_blob&&l.size===r.bytes&&r.commit===PC.sha&&r.path===I.source_prefix+"/"+l.path);}
 put("authority","author_final",F.sha===I.author_final&&F.sha==="ea3968f75180d875b901665bc183d93be8f9975a"&&F.parents.length===1&&F.parents[0].sha===PC.sha);
 put("authority","author_receipt_only",F.files.length===1&&F.files[0].status==="added"&&F.files[0].filename===I.source_prefix+"/PUBLICATION_READBACK.json");
 put("authority","author_actual_receipt",AR.source_commit===PC.sha&&AR.source_tree===PC.tree.sha&&AR.source_subtree===PS.sha&&AR.returned_source_checks.passed===115&&AR.returned_source_checks.failed===0&&AR.parser_invocations===0);
 for(const a of AR.complete_files){const r=I.references.find(x=>x.commit===PC.sha&&x.path===a.path);put("authority","author_whole_read:"+a.path.split("/").pop(),r&&eq(pin(a),pin(r)));}
 put("authority","native_actual_identity",NC.sha===I.runtime_core&&NC.sha==="b6f003fd882dafd709f38e792815b65e7bc9beeb"&&NC.tree.sha==="4f09df5f886323c6862a48ea4ea622fca634bd20");
 put("authority","native_actual_binding",SB.source_commit===NC.sha&&SB.source_tree===NC.tree.sha&&SB.source_prefix===I.runtime_prefix&&SB.source_subtree===NT.sha);
 put("authority","native_bound_contract",K.reviewed_commit===NC.sha&&K.source_identity_binding_pending===false&&K.required_report_schema==="p196-next-eight-return-frontier-control-review-v1");
 for(const id of ["types","union","controller","workflow","scope"]){const r=R[id],p=r.path.slice(I.runtime_prefix.length+1),l=NT.tree.find(x=>x.path===p);put("authority","native_leaf:"+id,l&&l.sha===r.git_blob&&l.size===r.bytes&&r.commit===NC.sha);}
 put("authority","baseline_whole_review",G.schema==="p196-independent-original-parser-source-review-v1"&&G.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&G.reviewed_commit===R.baseline_parser.commit&&G.source.git_blob===R.baseline_parser.git_blob&&G.source_tree===J("baseline_commit").tree.sha);
 put("authority","distinct_current_authorship",A.author==="Serotine95 /root"&&A.runtime_author==="Serotine134 /root/verification_access");
 put("authority","baseline_authorship_disclosure",G.source_author==="Serotine425"&&G.source_author_agent==="/root/v1_minimal_review"&&A.baseline_author==="Native117");
 let s=T.baseline_parser;put("delta","eleven_frames",D.frames.length===11);
 D.frames.forEach((f,i)=>{put("delta","forward:"+i,count(s,f.before)===f.count);s=s.split(f.before).join(f.after);});put("delta","complete_forward",s===P);
 for(let i=D.frames.length-1;i>=0;i--){const f=D.frames[i];put("delta","inverse:"+i,count(s,f.after)===f.count);s=s.split(f.after).join(f.before);}put("delta","complete_inverse",s===T.baseline_parser);
 put("delta","literal_generic",P.slice(0,25151)===T.baseline_parser.slice(0,25151)&&eq(H(P.slice(0,25151)),D.generic_prefix)&&D.generic_prefix.git_blob==="30c6a501955854458c77529902222c84b7fa877c");
 put("delta","complete_current_pins",eq(H(P),D.current_parser)&&eq(H(T["parser/STATIC_INPUTS.json"]),D.current_static)&&eq(A.parser,D.current_parser));
 put("delta","compiled_static_pin",P.includes("const NEXT_EIGHT_RETURN_FRONTIER_STATIC_PIN = "+JSON.stringify(D.current_static)+";")&&!/__CURRENT_/.test(P));
 put("static","current_identity",S.source_core===NC.sha&&S.source_prefix===I.runtime_prefix&&S.schema==="p196-next-eight-return-frontier-union132-parser-static-v1");
 put("static","exact_current_scope",eq(S.scope_template,C));put("static","exact_full_types",eq(S.fullTypes,V));
 put("static","fixed_counts",eq(S.fixed_counts,{modules:8,endpoints:21,native_stages:24,retained_providers:132,prospective_modules:140}));
 put("static","scope_counts",C.new_module_count===8&&C.new_endpoint_count===21&&C.new_native_stages===24&&C.old_module_count===132&&C.provider_union_count===132);
 put("static","scope_unarmed",C.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>C[k]===null));
 put("static","five_freeze_fields",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(S.freeze_fields,K.freeze_fields));
 put("static","controller_pin",eq(S.controller_pin,pin(R.controller)));put("static","union_pin",eq(S.provider_union_pin,pin(R.union)));
 const changed=Object.keys(S).filter(k=>!eq(S[k],B[k]));
 put("static","exact_eleven_changed_properties",eq(changed,["schema","source_core","source_prefix","controller_pin","scope_template","fullTypes","provider_union_pin","expectedOldObjects","fixed_counts","expected_step_names","expected_workflow_name"]));
 for(const k of ["expectedCheckerSha256","native_stage_pin","expected_workflow_path","expected_job_name","freeze_fields","transport_member","parser_limits"])put("static","literal:"+k,eq(S[k],B[k]));
 const p=T.controller,a=p.indexOf("    def stage("),b=a+1+p.slice(a+1).search(/\n    def [A-Za-z_]/)+1;
 put("static","current_stage_whole_pin",a>=0&&b>a&&eq(H(p.slice(a,b)),S.native_stage_pin)&&S.native_stage_pin.bytes===5290);
 put("static","bounded_limits",eq(S.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576}));
 put("workflow","current_name",T.workflow.startsWith("name: "+S.expected_workflow_name+"\n"));put("workflow","current_job",T.workflow.includes("\n  "+S.expected_job_name+":\n"));
 for(const [k,n]of Object.entries(S.expected_step_names))put("workflow","current_unique_step:"+k,count(T.workflow,"      - name: "+n+"\n")===1);
 put("workflow","actual_controller_references",count(T.workflow,I.runtime_prefix+"/prepare_next_history_gate.py")===5);
 put("workflow","transport_member",T.workflow.includes("$"+"{{ runner.temp }}/"+S.transport_member));
 put("providers","complete_132_map",U.providers.length===132&&U.provider_count===132&&U.ready_provider_count===132&&eq(S.expectedOldObjects,Object.fromEntries(U.providers.map(x=>[x.module,{bytes:x.object.bytes,sha256:x.object.sha256}]))));
 put("providers","literal_old129",Object.keys(B.expectedOldObjects).length===129&&Object.entries(B.expectedOldObjects).every(([m,p])=>eq(p,S.expectedOldObjects[m])));
 put("providers","three_admitted_additions",eq(U.providers.map(x=>x.module).filter(m=>!(m in B.expectedOldObjects)),["P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection","P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction","P196.Actual196NongrowthAdjacency.TwoTenFifteenFourFourthSelection"]));
 for(const x of U.providers)put("providers",x.module,eq(S.expectedOldObjects[x.module],{bytes:x.object.bytes,sha256:x.object.sha256})&&Number.isSafeInteger(x.object.bytes)&&x.object.bytes>0&&/^[0-9a-f]{64}$/.test(x.object.sha256));
 put("types","8_ordered_modules_21_interfaces",V.modules.length===8&&eq(V.modules.map(x=>x.module),C.targets.map(x=>x.module))&&V.modules.reduce((n,x)=>n+x.endpoints.length,0)===21&&new Set(V.modules.flatMap(x=>x.endpoints)).size===21);
 for(let i=0;i<8;i++){
  const m=V.modules[i],t=C.targets[i],name=m.module.split(".").pop(),id="target/"+name+"/",src=T[id+"source"],aud=T[id+"audit"],g=J(id+"genuine"),api=J(id+"api");
  put("types","endpoints:"+name,eq(m.endpoints,t.endpoints)&&eq(m.endpoints,g.endpoints)&&g.explicit_imported_types===m.endpoints.length&&api.explicit_imported_types===m.endpoints.length);
  put("types","source_origin:"+name,t.source_origin_commit===R[id+"source"].commit&&t.source_origin_path===R[id+"source"].path&&t.source_git_blob===R[id+"source"].git_blob&&g.source.commit===t.source_origin_commit&&g.source.path===t.source_origin_path);
  put("types","audit_origin:"+name,t.audit_origin_commit===R[id+"audit"].commit&&t.audit_origin_path===R[id+"audit"].path&&t.audit_git_blob===R[id+"audit"].git_blob&&g.audit.commit===t.audit_origin_commit&&g.audit.path===t.audit_origin_path);
  put("types","genuine_authority:"+name,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&t.original_source_review.commit===R[id+"genuine"].commit&&t.original_source_review.path===R[id+"genuine"].path&&t.original_source_review.git_blob===R[id+"genuine"].git_blob);
  for(const kind of ["source","audit"])put("types","actual_copy:"+name+":"+kind,NT.tree.some(x=>x.path===t[kind+"_path"].slice(I.runtime_prefix.length+1)&&x.sha===R[id+kind].git_blob&&x.size===R[id+kind].bytes));
  put("types","imports:"+name,eq([...src.matchAll(/^import\s+([^\r\n]+)$/gm)].map(x=>x[1]),t.imports));
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])put("types","full_map:"+name+":"+k,eq(Object.keys(m[k]),m.endpoints)&&eq(m[k],api[k])&&eq(m[k],g[k]));
  const ex=[...aud.matchAll(/^example\b/gm)];put("types","all_imported_examples:"+name,ex.length===m.endpoints.length);
  for(let j=0;j<m.endpoints.length;j++){const ep=m.endpoints[j],needle="theorem "+ep.split(".").pop(),at=src.indexOf(needle),start=at+needle.length,end=src.indexOf(":=",start),as=ex[j].index+7,ae=aud.indexOf(":=",as),tail=aud.slice(ae+2,ex[j+1]?.index??aud.length);
   put("types","source_raw:"+ep,at>=0&&src.slice(start,end)===m.raw_public_types[ep]);
   put("types","audit_raw:"+ep,aud.slice(as,ae)===m.raw_expanded_types[ep]);
   put("types","raw_full_agreement:"+ep,m.raw_public_types[ep]===m.raw_expanded_types[ep]&&m.raw_public_types[ep].trim()===m.full_public_types[ep]&&m.full_public_types[ep]===m.full_expanded_types[ep]);
   const args=m.argument_order[ep],tokens=tail.split(/\n\s*(?:#print|end\b)/)[0].trim().replace(/^by\s+/,"").replace(/^exact\s+/,"").trim().split(/\s+/);
   put("types","complete_caller:"+ep,args.length===m.explicit_argument_counts[ep]&&eq(tokens,[ep,...args]));
  }
 }
 const W=P.slice(25151),required=[
 'fixed.source_core === "b6f003fd882dafd709f38e792815b65e7bc9beeb"',
 'input.schema !== "p196-next-eight-return-frontier-union132-original-input-v1"',
 'H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256})',
 'suppliedOrigin.git_blob === terminal.git_blob','suppliedCommit.tree.sha === suppliedOrigin?.tree',
 'H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))','scope.source_commit === fixed.source_core',
 'scope.root_control_review.commit !== scope.independent_control_review.commit',
 'nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))',
 'bundleLines.length <= 1','if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed")',
 'base.verified_accepted_modules.length === 8 && base.native_stage_count === 24',
 '["failure","cancelled","timed_out"].includes(native.conclusion)','cleanStep(collect) && bundle !== null',
 'const allChecks = checks.concat(base?.checks || [])','const valid = failures.length === 0 && base?.transcript_valid === true',
 'const verifiedNames = valid ? base.verified_accepted_modules : []','const accepted = valid ? base.accepted.filter',
 'all_selected_modules_admitted:valid && accepted.length === 8','partial_acceptance_verified:valid && accepted.length > 0 && !full',
 'partition:valid ? base.partition : null','reported_accepted_markers:base?.accepted || []',
 'source_origin:{commit:target.source_origin_commit,path:target.source_origin_path',
 'audit_origin:{commit:target.audit_origin_commit,path:target.audit_origin_path',
 'source_review:target.original_source_review, full_type_inventory:types',
 'source_controller_pin:fixed.controller_pin','retained_provider_union_pin:fixed.provider_union_pin',
 'terminal_origin:suppliedOrigin, received_carrier:null','retained_provider_count:132, provider_retention_performed:false',
 'This pure function cannot independently enforce that an external caller invokes it only once.',
 'This pure parser does not independently fetch or authenticate GitHub metadata or Git ancestry.',
 'original_endpoint_requests:0, artifact_requests:0, opaque_body_reads:0','native_processes:0, accepted_proof_replays:0, ref_mutations:0'
 ];
 required.forEach((x,i)=>put("protocol","preserved_obligation:"+i,W.includes(x)));
 put("protocol","prechecks_before_single_generic_call",count(W,"base = verifyNativeTranscript({")===1&&W.indexOf('if (checks.some(row => !row.pass))')<W.indexOf("base = verifyNativeTranscript({"));
 put("protocol","no_new_io",!/\b(require|fetch|exec|spawn|readFileSync|writeFileSync|eval|Function)\s*\(/.test(W));
 put("protocol","current_export",W.endsWith("module.exports = {\n  verifyNextEightReturnFrontierNativeTranscript,\n  NEXT_EIGHT_RETURN_FRONTIER_STATIC_PIN,\n  NEXT_EIGHT_RETURN_FRONTIER_BASELINE_PIN\n};\n"));
 const groups=Object.fromEntries([...new Set(checks.map(x=>x.group))].map(g=>[g,{passed:checks.filter(x=>x.group===g&&x.pass).length,failed:checks.filter(x=>x.group===g&&!x.pass).length}]));
 return {schema:"p196-next-eight-parser-recovered-independent-checks-v1",reviewed_commit:I.reviewed_core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,groups,checks,parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,old_suite_reexecutions:0,author_checker_reexecutions:0};
}
module.exports={reviewRecoveredParser};
