function verifyMiddleSixNextPacket(files,H){
 const checks=[],cache=new Map(),C=(name,pass)=>checks.push({name,pass:pass===true});
 const F=p=>{if(typeof files[p]!=="string")throw Error("Missing whole input "+p);return files[p];},J=p=>JSON.parse(F(p));
 const fp=t=>{if(!cache.has(t))cache.set(t,H.fingerprint(t));return cache.get(t);};
 const pin=(t,p)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(t)[k]===p[k]);
 const eq=(a,b)=>H.canon(a)===H.canon(b),count=(s,t)=>s.split(t).length-1;
 const s=J("SOURCE_SCOPE.json"),m=J("SOURCE_MANIFEST.json"),t=J("PUBLIC_TYPES.json"),c=J("SOURCE_COMPOSITION.json");
 const src=F(m.source.file),aud=F(m.audit.file),pt=J("parent/PUBLIC_TYPES.json"),pr=J("PARENT_GIT_ROWS.json"),rows=new Map(pr.rows.map(r=>["parent/"+r.path,r]));
 C("source.whole",pin(src,m.source));C("audit.whole",pin(aud,m.audit));
 C("type.source",pin(src,t.source));C("type.audit",pin(aud,t.audit));
 C("scope.source_only",s.status==="SOURCE_ONLY_UNCOMPILED"&&s.native_acceptance===false&&s.new_object===null);
 C("scope.full_boundary",t.original_binders===17&&t.original_premises===14&&t.original_conclusion_implications===5&&t.additional_public_premises===0&&eq(t.new_public_premises,[]));
 C("source.single_parent_import",eq(src.match(/^import .+$/gm),["import "+c.imports[0]])&&c.imports.length===1);
 C("source.namespace",src.includes("namespace "+t.module+"\n")&&src.endsWith("end "+t.module+"\n"));
 C("source.complete_public_type",count(src,"theorem "+t.endpoint.split(".").at(-1)+t.complete_source_type+c.new_public_body)===1);
 C("audit.complete_literal_type",count(aud,"example"+t.complete_literal_audit_type+" := by\n")===1);
 C("audit.direct_full_endpoint",aud.includes("exact "+t.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 C("source.axioms_print",src.includes("#print axioms "+t.endpoint.split(".").at(-1)));
 C("audit.axioms_print",aud.includes("#print axioms "+t.endpoint));
 C("public_body.whole",pin(c.new_public_body,c.new_public_body_identity));
 C("row_definition.whole",pin(c.row_definition,c.row_definition_identity)&&count(src,c.row_definition)===1);
 const mark="columnSum d L 9 = 17 →\n";
 for(const [k,pk] of [["complete_source_type","parent_complete_source_type"],["complete_literal_audit_type","parent_complete_literal_audit_type"]]){
  const old=pt[k],at=old.indexOf(mark)+mark.length,append=k==="complete_source_type"?t.new_appendix:t.new_appendix.replaceAll("ThirteenSixTenNextRows",t.module+".ThirteenSixTenNextRows");
  C("parent_record."+k,t[pk]===old);C("original_telescope."+k,t[k].slice(0,at)===old.slice(0,at));
  C("complete_parent_inverse."+k,t[k]===old.slice(0,at)+"    (\n"+old.slice(at)+"\n    ) ∧"+append);
 }
 C("no_placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(src.replace(/\/-[^]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));
 C("no_uniform_corridor_assumption",!c.new_public_body.includes("nine_step")&&!c.new_public_body.includes("first_non_nine_same_selected"));
 C("same_witness_return",c.new_public_body.includes("a, p, V, W, ha, hp, hV24, hWV, hLW"));
 C("no_whole_branch_exclusion",s.whole_branch_exclusion===false);
 const copies=J("EXACT_PRIVATE_COPIES.json");C("copies.count",copies.count===16&&copies.bindings.length===16);
 for(const r of copies.bindings){
  const provider=F(r.provider_file),i=provider.indexOf("private theorem "+r.name),n=provider.slice(i+1).search(/\n(?:private )?(?:theorem|def) /),body=n<0?provider.slice(i):provider.slice(i,i+n+2),at=src.indexOf(body);
  C("copy.provider."+r.name,pin(body,r.provider_complete_declaration));
  C("copy.current."+r.name,pin(body,r.current_complete_declaration));
  C("copy.unique."+r.name,count(src,body)===1);
  C("copy.offset."+r.name,at>=0&&H.utf8(src.slice(0,at)).length===r.source_byte_offset);
 }
 const fresh=J("NEW_LEMMA_BINDINGS.json");C("new.count",fresh.count===11&&fresh.bindings.length===11);
 for(const r of fresh.bindings){
  C("new.body."+r.name,pin(r.complete_declaration,r.full_declaration));
  C("new.unique."+r.name,count(src,r.complete_declaration)===1);
  C("new.header."+r.name,r.complete_declaration.startsWith(r.header+":= by"));
  C("new.offset."+r.name,src.indexOf(r.complete_declaration)===r.source_char_start&&H.utf8(src.slice(0,r.source_char_start)).length===r.source_byte_start);
 }
 C("declarations.total",src.match(/^(?:private )?(?:theorem|def) /gm).length===29);
 const api=J("CURRENT_API_BINDINGS.json"),oldApi=J("parent/CURRENT_API_BINDINGS.json");
 C("api.core_count",api.core_primary_headers.length===5);
 for(const r of api.core_primary_headers){const body=F(r.provider_file);C("api.whole."+r.name,pin(body,r.provider));C("api.header."+r.name,pin(r.header,r.header_identity)&&body.slice(r.char_start,r.char_start+r.header.length)===r.header);C("api.offset."+r.name,H.utf8(body.slice(0,r.char_start)).length===r.byte_start);}
 C("api.inherited_count",api.inherited_primary_headers.length===oldApi.inherited_primary_headers.length);
 for(let i=0;i<api.inherited_primary_headers.length;i++){const r=api.inherited_primary_headers[i],old=oldApi.inherited_primary_headers[i],row=rows.get(r.current_provider_file);C("api.inherited_header."+r.name,r.header===old.header&&eq(r.header_identity,old.header_identity));C("api.inherited_provider."+r.name,!!row&&row.git_blob_sha1===r.current_provider_identity.git_blob_sha1&&row.bytes===r.current_provider_identity.bytes);}
 const scalar=J("NEW_SCALAR_DATA_CHECKS.json"),early=J("AUTHOR_EARLY_CHECKS.json");
 C("scalar.existing17",scalar.status==="PASS_NEW_SCALAR_DATA"&&scalar.check_count===17&&scalar.failed===0&&scalar.checks.every(x=>x.pass));
 C("scalar.raw_one_rows",scalar.models.actual_after_1.length===3);C("scalar.raw_ten_rows",scalar.models.actual_after_10.length===8);
 const literal=[...c.row_definition.matchAll(/u = (\d+) ∧ t = (\d+) ∧ r = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)/g)].map(x=>x.slice(1).map(Number)),sort=xs=>xs.map(x=>JSON.stringify(x)).sort();
 C("scalar.eight_row_literal",eq(sort(literal),sort(scalar.models.actual_after_10)));
 C("early.existing10",early.failed===0&&early.check_count===10&&early.checks.every(x=>x.pass));
 C("parent.actual_git_tree",pr.rows.length===498&&H.buildGitTree(pr.rows,H).sha===pr.packet_tree);
 const cl=J("EXACT_SOURCE_CLOSURE.json"),oldCl=J("parent/EXACT_SOURCE_CLOSURE.json");
 C("closure.frozen_basis",cl.accepted_inputs===60&&cl.pending_dependencies===6&&cl.total_nodes===67&&cl.project_edges===104&&cl.standard_edges===5);
 C("closure.one_new_edge",eq(cl.graph.slice(0,-1),oldCl.graph)&&eq(cl.graph.at(-1),[t.module,[c.imports[0]]]));
 C("closure.accepted_modules_unchanged",eq(cl.accepted_modules,oldCl.accepted_modules));
 C("closure.Std_edges_unchanged",eq(cl.standard_import_edges,oldCl.standard_import_edges));
 const graph=new Map(cl.graph),seen=new Set(),active=new Set();
 function dfs(n){if(seen.has(n))return;if(active.has(n)||!graph.has(n))throw Error("invalid graph "+n);active.add(n);for(const x of graph.get(n))if(x!=="Std")dfs(x);active.delete(n);seen.add(n);}
 dfs(t.module);C("closure.reachable67",seen.size===67&&cl.topological_order.length===67&&cl.topological_order.every(x=>seen.has(x)));
 C("closure.project104",cl.graph.reduce((n,[,ds])=>n+ds.filter(x=>x!=="Std").length,0)===104);
 for(const p of cl.pending){const a=rows.get(p.source.file),b=rows.get(p.audit.file);C("closure.source."+p.module,!!a&&a.git_blob_sha1===p.source.git_blob_sha1&&a.bytes===p.source.bytes);C("closure.audit."+p.module,!!b&&b.git_blob_sha1===p.audit.git_blob_sha1&&b.bytes===p.audit.bytes);C("closure.native_pending."+p.module,p.native_acceptance===null&&p.object===null);}
 const dep=J("CURRENT_DEPENDENCY_RESOLUTION.json"),accepted=J(cl.accepted_manifest_file);
 C("accepted.manifest60",accepted.imports.length===60&&accepted.records.length===0);
 C("accepted.manifest_bytes",pin(F(cl.accepted_manifest_file),dep.accepted_manifest));
 C("accepted.Case_receipt",pin(F(dep.Case_admission.file),dep.Case_admission)&&J(dep.Case_admission.file).native_acceptance===true);
 C("current.no_admission",dep.new_native_acceptance===null&&dep.new_object===null);
 for(const q of dep.inherited_locator_resolutions){const r=rows.get(q.current_file);C("historical.path."+q.module,!!r&&r.git_blob_sha1===q.git_blob_sha1&&q.actual_parent_file==="parent/"+q.historical_file);}
 C("historical.Twentieth_readback",dep.current_Twentieth_source.historical_review_readback_commit==="6f307f67926894798f0139a448f8826a0d079cc4"&&dep.current_Twentieth_source.current_source_review_readback_commit==="b3517a60b1785ae46c4ed64bdd01b8a9f34e0c97");
 for(const r of dep.genuine_parent_reviews){const v=J(r.review.file),rb=J(r.readback.file),p=r.prefix,expected=p==="MIDDLESIX"?"b98f3c17d79357a487a2661711dcb69287c65bc5":pr.commit,provider=p==="MIDDLESIX"?"reference/MiddleSixSource.lean.txt":"reference/ForwardSource.lean.txt";
  C("review.whole."+p,pin(F(r.review.file),r.review));C("review.readback_whole."+p,pin(F(r.readback.file),r.readback));
  C("review.candidate."+p,v.candidate.commit===expected);C("review.source."+p,pin(F(provider),v.source));
  C("review.source_only."+p,v.status==="PASS_UNCOMPILED"&&v.compiled===false&&v.native_acceptance===false&&v.new_object===null);
  C("review.boundary."+p,v.original_binders===17&&v.original_premises===14&&v.original_conclusion_implications===5);
  C("review.readback."+p,rb.review.commit===r.commit&&rb.status==="PASS_COMPLETE_INDEPENDENT_SOURCE_REVIEW_READBACK");
  C("review.old_suites_unchanged."+p,v.static_verification.failed===0&&v.static_verification.historical_suites_rerun===0);
 }
 const claim=s.ownership_snapshot,authority=J("parent/reference/FROZEN_ROOT_RECOVERY70.json"),found=[];
 function walk(v){if(!v||typeof v!=="object")return;if(v.taskId===claim.taskId&&v.fence===claim.fence)found.push(v);for(const x of Object.values(v))walk(x);}
 walk(authority);
 C("ownership.actual_f9",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===9&&found.some(v=>["taskId","agentNumber","owner","fence","expiresAt","status","resultEventId","updatedAt"].every(k=>v[k]===claim[k])));
 const final=J("FINAL_STATUS.json"),reset=J("history/RUNTIME_REPLACEMENT.json");
 C("final.source_only",final.status==="SOURCE_ONLY_UNCOMPILED"&&final.native_acceptance===false&&final.new_object===null&&final.current_source_review===null&&final.global_result==="UNDECIDED");
 C("final.no_execution",Object.values(final.execution).every(v=>v===0));
 C("early.source_audit_unchanged",pin(src,s.early_source.source)&&pin(aud,s.early_source.audit)&&s.early_source.source_unchanged===true);
 C("runtime_unknown_preserved",reset.outcome==="UNKNOWN_RUNTIME_REPLACED"&&reset.external_mutation_in_flight===false&&reset.native_in_flight===false&&reset.original_in_flight===false);
 const failed=checks.filter(x=>!x.pass).length;
 return{schema:1,status:failed?"FAIL_CURRENT_MIDDLESIX_NEXT_DATA":"PASS_CURRENT_MIDDLESIX_NEXT_DATA",check_count:checks.length,failed,checks,qualification:"Current complete-body, source composition, exact types, graph and authority DATA. The 17 saved scalar checks are authenticated without rerun. The pre-reset unpublished structural attempt remains UNKNOWN.",execution:{Lean:0,native:0,originals:0,old_suites:0,scalar_reruns:0}};
}
