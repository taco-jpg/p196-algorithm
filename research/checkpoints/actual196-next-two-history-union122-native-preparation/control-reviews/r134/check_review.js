function canonical(value) {
 if (Array.isArray(value)) return "["+value.map(canonical).join(",")+"]";
 if (value && typeof value==="object") return "{"+Object.keys(value).sort().map(k=>JSON.stringify(k)+":"+canonical(value[k])).join(",")+"}";
 return JSON.stringify(value);
}
function equal(a,b){return canonical(a)===canonical(b);}
function clone(v){return JSON.parse(JSON.stringify(v));}
function applyText(body,frames,reverse=false){
 let out=body;
 for(const f of reverse?[...frames].reverse():frames){
  const a=reverse?f.after:f.before,b=reverse?f.before:f.after;
  if(!a || out.split(a).length-1!==f.count) throw Error("Text frame multiplicity: "+a.slice(0,80));
  out=out.split(a).join(b);
 }
 return out;
}
function assignOrdered(parent,key,value,index){
 if(index===undefined){parent[key]=clone(value);return;}
 const rows=Object.entries(parent);rows.splice(index,0,[key,clone(value)]);
 for(const k of Object.keys(parent))delete parent[k];for(const [k,v]of rows)parent[k]=v;
}
function applyEdits(input,edits,reverse=false){
 let root=clone(input);
 for(const e of reverse?[...edits].reverse():edits){
  const path=e.path,where=path.reduce((p,k)=>p[k],root);
  let p=root;for(const k of path.slice(0,-1))p=p[k];const key=path.at(-1);
  const a=reverse?e.after:e.before,b=reverse?e.before:e.after;
  if(e.op==="replace"){if(!equal(where,a))throw Error("JSON replace "+path.join("."));p[key]=clone(b);}
  else if(e.op==="splice"){if(!Array.isArray(where)||!equal(where.slice(e.index,e.index+a.length),a))throw Error("JSON splice");where.splice(e.index,a.length,...clone(b));}
  else if(e.op==="order"){if(!equal(Object.keys(where),a))throw Error("JSON order");const vals=b.map(k=>[k,where[k]]);for(const k of Object.keys(where))delete where[k];for(const [k,v]of vals)where[k]=v;}
  else if((e.op==="add"&&!reverse)||(e.op==="remove"&&reverse)){if(Object.prototype.hasOwnProperty.call(p,key))throw Error("JSON add exists");assignOrdered(p,key,b,reverse?e.index:undefined);}
  else if((e.op==="remove"&&!reverse)||(e.op==="add"&&reverse)){if(!equal(where,a))throw Error("JSON remove");delete p[key];}
  else throw Error("Unknown JSON edit");
 }
 return root;
}
function jsonText(v){return JSON.stringify(v,null,2)+"\n";}
function splitBlocks(s,indent=""){
 const re=new RegExp("^"+indent+"(?:def|class)\\s+([A-Za-z_][A-Za-z_0-9]*)[^\\n]*\\n","gm"),ms=[...s.matchAll(re)],out={};
 for(let i=0;i<ms.length;i++)out[ms[i][1]]=s.slice(ms[i].index,ms[i+1]?.index??s.length);
 return out;
}
function pythonLiteral(s,name){
 const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("No constant "+name);
 const start=m.index+m[0].length,ch=s[start];
 if(ch==="["||ch==="{"){
  let depth=0,quoted=false,escaped=false;for(let i=start;i<s.length;i++){const c=s[i];if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c==="["||c==="{")depth++;else if(c==="]"||c==="}"){depth--;if(depth===0)return JSON.parse(s.slice(start,i+1));}}
 }
 const end=s.indexOf("\n",start),expr=s.slice(start,end<0?s.length:end).trim();
 if(/^[A-Z_0-9]+(?:\+[A-Z_0-9]+)+$/.test(expr))return expr.split("+").flatMap(n=>pythonLiteral(s,n));
 return JSON.parse(expr);
}
function pinEqual(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}

function checkNative122Review(I,B,H){
 const digest=H,hashCache=new Map();H=t=>{if(!hashCache.has(t))hashCache.set(t,digest(t));return hashCache.get(t);};
 const checks=[],check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(ok?{}:{detail:detail===undefined?null:detail})});
 const J=k=>JSON.parse(B[k]),C=J("contract"),S=J("scope"),D=J("delta"),F=J("functions"),RD=J("restoration_delta");
 const current=p=>{const x=Object.entries(I.references).find(([k,r])=>r.commit===I.core&&r.path===I.prefix+"/"+p);if(!x)throw Error("missing current "+p);return B[x[0]];};
 const referenced=o=>{const x=Object.entries(I.references).find(([k,r])=>r.commit===o.commit&&r.path===o.path);if(!x)throw Error("missing ordinary "+o.path);return B[x[0]];};
 const pair=r=>({source:{bytes:r.source.bytes,sha256:r.source.sha256},object:{bytes:r.object.bytes,sha256:r.object.sha256}});
 for(const[k,r]of Object.entries(I.references))check("whole-reference:"+k,pinEqual(H(B[k]),r));
 check("actual-core-identity",I.core==="2e41cd746530afd284d926065223b7e140f4f080"&&I.metadata.core.sha===I.core&&I.metadata.core.tree.sha===I.core_tree);
 check("source-parent",equal(I.metadata.core.parents.map(x=>x.sha),["8c6563eca4ea071b20012c5978d6c19091556c0b"]));
 for(const[a,b]of [["8c6563eca4ea071b20012c5978d6c19091556c0b","9cd4da228c33e4df5418d6c1dcc979d7762f3060"],["9cd4da228c33e4df5418d6c1dcc979d7762f3060","3b199c165d9cb07052f5f601fc112ab4d50be82c"]])check("data-ancestry:"+a,equal(I.metadata.commits[a].parents.map(x=>x.sha),[b]));
 check("actual-binding-parent",I.metadata.binding.sha===I.binding&&equal(I.metadata.binding.parents.map(x=>x.sha),[I.core]));
 const CC=J("core_contract"),CR=J("core_readiness");
 check("binding-contract-two-values",B.contract===jsonText({...CC,reviewed_commit:I.core,source_identity_binding_pending:false}));
 check("binding-readiness-two-values",B.bound_readiness===jsonText({...CR,source_core:I.core,current_source_identity_bound:true}));
 check("binding-role-invariance",equal(C.roles,CC.roles)&&Object.keys(C.roles).length===64);
 check("bound-report-contract",C.required_report_schema==="p196-next-two-union122-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 const ctl=B.role_controller,pins=pythonLiteral(ctl,"INPUT_PINS"),controls=pythonLiteral(ctl,"CONTROL_FILES"),execs=pythonLiteral(ctl,"EXECUTABLE_INPUT_FILES");
 check("interface-cardinality",Object.keys(pins).length===61&&controls.length===78&&execs.length===69);
 for(const[n,r]of Object.entries(C.roles))check("role:"+n,r.path.startsWith(I.prefix+"/")&&pinEqual(H(B["role_"+n]),r));
 for(const[p,r]of Object.entries(pins))check("input-pin:"+p,pinEqual(H(current(p)),r));
 for(const p of controls)check("whole-control:"+p,typeof current(p)==="string");
 check("executable-controls-subset",execs.every(p=>controls.includes(p))&&new Set(execs).size===69);
 check("fixed-scope",S.new_module_count===2&&S.new_endpoint_count===3&&S.new_native_stages===6&&S.old_module_count===122&&S.provider_union_count===122);
 check("unarmed-scope",S.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
 check("zero-old-work",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false);
 check("all-restoration-bindings-ready",Object.keys(S).filter(k=>k.endsWith("_binding_pending")).every(k=>S[k]===false)&&S.pending122_dependencies.length===0);
 check("remaining-original-indexes",equal(S.targets.map(t=>t.previous_target_index),[4,5])&&S.targets.every(t=>t.native_status==="SOURCE_REVIEWED_UNCOMPILED"));
 check("controller-target-list",equal(J("current_RUNTIME_TARGETS.json").targets,S.targets)&&equal(pythonLiteral(ctl,"EXPECTED_MODULES"),S.targets.map(t=>t.module))&&equal(pythonLiteral(ctl,"EXPECTED_ENDPOINTS"),S.targets.flatMap(t=>t.endpoints)));
 check("descriptor-literal",ctl.includes(C.target_descriptor_sha256)&&C.target_descriptor_sha256==="960db1bc142c73ff9314b5f51f51b9fb85eeee22188a220148d05b4645c7aaeb");
 check("twenty-pairs",D.file_pairs.length===20);
 for(let i=0;i<D.file_pairs.length;i++){
  const p=D.file_pairs[i],old=B["baseline_"+i],cur=current(p.path);let fwd,inv;
  check("delta-before:"+p.path,pinEqual(H(old),p.before));check("delta-after:"+p.path,pinEqual(H(cur),p.after_pin));
  if(p.kind==="literal-text-frames"){fwd=applyText(old,p.frames);inv=applyText(cur,p.frames,true);}
  else if(p.kind==="json-edits"){fwd=jsonText(applyEdits(JSON.parse(old),p.edits));inv=jsonText(applyEdits(JSON.parse(cur),p.edits,true));}
  else{
   const a=JSON.parse(old),ae=a.entries;delete a.entries;
   const joined=[...ae.map(e=>({...e,cache_path:e.cache_path.replace(p.before_prefix,p.after_prefix)})),...p.added_entries];
   const rows=Object.entries(applyEdits(a,p.metadata_edits));rows.splice(p.after_entries_key_index,0,["entries",p.output_entry_permutation.map(x=>joined[x])]);fwd=jsonText(Object.fromEntries(rows));
   const c=JSON.parse(cur),ce=c.entries;delete c.entries;const order=[];p.output_entry_permutation.forEach((orig,j)=>order[orig]=ce[j]);
   const be=order.slice(0,p.baseline_entries).map(e=>({...e,cache_path:e.cache_path.replace(p.after_prefix,p.before_prefix)})),qr=Object.entries(applyEdits(c,p.metadata_edits,true));qr.splice(p.before_entries_key_index,0,["entries",be]);inv=jsonText(Object.fromEntries(qr));
  }
  check("delta-forward:"+p.path,fwd===cur);check("delta-inverse:"+p.path,inv===old);
 }
 check("literal-frame-counts",equal(D.file_pairs.slice(0,4).map(p=>p.frames.length),[48,2,3,6]));
 const ob=splitBlocks(B.baseline_0),nb=splitBlocks(ctl),om=splitBlocks(ob.NativeGate,"    "),nm=splitBlocks(nb.NativeGate,"    ");
 check("callable-partition",Object.keys(nb).length===28&&Object.keys(nm).length===7&&equal(Object.keys(ob),Object.keys(nb)));
 for(const h of F.controller)check("top-block:"+h.name,pinEqual(H(ob[h.name]),h.before)&&pinEqual(H(nb[h.name]),h.after)&&(ob[h.name]===nb[h.name])===h.literal);
 for(const h of F.native_methods)check("native-method:"+h.name,pinEqual(H(om[h.name]),h.before)&&pinEqual(H(nm[h.name]),h.after)&&(om[h.name]===nm[h.name])===h.literal);
 check("literal-counts",F.controller.filter(x=>x.literal).length===23&&F.native_methods.filter(x=>x.literal).length===5);
 check("strict-stage-literal",nm.stage===om.stage&&H(nm.stage).bytes===5290&&H(nm.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 check("reader-callables-literal",equal(splitBlocks(B.baseline_1),splitBlocks(B.role_origin_cache_adapter)));
 check("source-review-exact-allowlist-adaptation",Object.keys(splitBlocks(B.baseline_2)).filter(n=>n!=="validate").every(n=>splitBlocks(B.baseline_2)[n]===splitBlocks(B.role_source_review_contract)[n])&&F.source_review_contract_constants_only.exact_substitutions.reduce((s,[a,b])=>s.split(a).join(b),splitBlocks(B.baseline_2).validate)===splitBlocks(B.role_source_review_contract).validate);
 const oldRest=B.role_received_small_fourth_restorer,newRest=B.role_received_native119_three_restorer,orb=splitBlocks(oldRest),nrb=splitBlocks(newRest);
 check("restorer-baseline",pinEqual(H(oldRest),RD.baseline)&&RD.frames.length===40);
 check("restorer-forward",applyText(oldRest,RD.frames)===newRest);check("restorer-inverse",applyText(newRest,RD.frames,true)===oldRest);
 for(const h of F.restorer_utility_bindings)check("restorer-utility:"+h.name,orb[h.name]===nrb[h.name]&&pinEqual(H(nrb[h.name]),h.after)&&pinEqual(H(orb[h.name]),h.before));
 check("nine-literal-utilities",F.restorer_utility_bindings.length===9&&F.restorer_utility_bindings.every(h=>h.literal));
 check("literal-validator",H(B.role_received_original_validator).bytes===14690&&H(B.role_received_original_validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");

 const inv=J("role_full_type_inventory"),U=J("role_complete_provider_union"),U119=J("role_base119_provider_union"),P=J("role_project_closure"),plan=J("role_received_native119_three_restoration_plan");
 check("complete122",U.provider_count===122&&U.source_object_files===244&&U.providers.length===122&&U.order.length===122&&new Set(U.order).size===122);
 check("literal119-rows",equal(U.providers.slice(0,119),U119.providers)&&equal(U.order.slice(0,119),U119.order)&&U119.provider_count===119&&U119.source_object_files===238);
 check("exact-three-appended",equal(U.order.slice(119),plan.module_order)&&equal(U.order,U.providers.map(p=>p.module)));
 check("accepted-imports-excluded-targets",S.targets.every(t=>!U.order.includes(t.module))&&plan.module_order.every(m=>!S.targets.some(t=>t.module===m)));
 const oldSet=new Set(),topology=[];for(const r of U.providers){topology.push(r.imports.every(m=>m==="Std"||oldSet.has(m)));oldSet.add(r.module);}check("provider-topological-order",topology.every(Boolean));
 check("prospective124",P.project_order.length===124&&equal(P.project_order,[...U.order,...S.targets.map(t=>t.module)])&&P.old_module_count===122&&P.new_module_count===2&&P.new_endpoint_count===3&&P.new_native_stages===6);
 check("edge-domain124",equal(Object.keys(P.project_edges).sort(),[...P.project_order].sort()));
 for(const r of [...U.providers,...S.targets])check("graph-imports:"+r.module,equal(P.project_edges[r.module],r.imports.filter(m=>m!=="Std"))&&r.imports.every(m=>m==="Std"||P.project_order.indexOf(m)<P.project_order.indexOf(r.module)));
 check("full-inventory",inv.modules.length===2&&inv.new_endpoint_count===3&&equal(inv.modules.map(x=>x.module),S.targets.map(x=>x.module)));
 for(let i=0;i<2;i++){
  const t=S.targets[i],r=J("target"+i+"_review"),v=inv.modules[i],source=B["target"+i+"_source"],audit=B["target"+i+"_audit"];
  check("target"+i+"-literal-source-audit-review",source===B["origin"+i+"_source"]&&audit===B["origin"+i+"_audit"]&&B["target"+i+"_review"]===B["origin"+i+"_review"]);
  check("target"+i+"-full-source-audit-pins",pinEqual(H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pinEqual(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  check("target"+i+"-genuine-binding",r.schema===t.source_review_schema&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===t.review_snapshot_commit&&r.source_origin_commit===t.source_origin_commit&&r.audit_origin_commit===t.audit_origin_commit&&r.native_acceptance===false&&r.checks_failed===0);
  for(const role of ["source","audit"]){
   const e=r[role],ks=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=ks.filter(k=>k in r).map(k=>r[k]);if("commit"in e)values.push(e.commit);
   const aliases=["git_blob","git_blob_sha1"].filter(k=>k in e).map(k=>e[k]);
   check("target"+i+"-"+role+"-all-aliases",values.length>0&&values.every(x=>x===t[role+"_origin_commit"])&&aliases.length>0&&aliases.every(x=>x===t[role+"_git_blob"])&&e.path===t[role+"_origin_path"]);
  }
  const th=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...audit.matchAll(/^example\b/gm)];
  check("target"+i+"-full-declaration-count",th.length===t.endpoints.length&&ex.length===t.endpoints.length);
  for(let q=0;q<t.endpoints.length;q++){
   const e=t.endpoints[q],m=th[q],a=ex[q],raw=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)),ra=audit.slice(a.index+a[0].length,audit.indexOf(":=",a.index+a[0].length));
   check("target"+i+"-literal-type:"+q,t.module+"."+m[1]===e&&raw===v.raw_public_types[e]&&ra===v.raw_expanded_types[e]&&raw===ra);
   check("target"+i+"-genuine-four-maps:"+q,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>r[k][e]===v[k][e])&&raw.trim()===v.full_public_types[e]&&ra.trim()===v.full_expanded_types[e]);
   check("target"+i+"-caller-contract:"+q,equal(r.argument_order[e],t.argument_order[e])&&r.explicit_argument_counts[e]===t.explicit_argument_counts[e]&&t.argument_order[e].length===t.explicit_argument_counts[e]);
  }
  check("target"+i+"-imports",equal([...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),t.imports));
  const commands=[...source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>({command:m[1],at:m.index})),start=source.indexOf("namespace "+t.source_axiom_namespace),end=source.lastIndexOf("end "+t.source_axiom_namespace);
  check("target"+i+"-source-axioms",equal(commands.map(x=>x.command),t.source_axiom_commands)&&equal(commands.map(x=>x.command.includes(".")?x.command:t.source_axiom_namespace+"."+x.command),t.endpoints)&&commands.every(x=>x.command.includes(".")||start>=0&&end>start&&x.at>start&&x.at<end));
  check("target"+i+"-audit-axioms",equal([...audit.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),t.endpoints));
 }
 check("numeric-one-type",typeof J("target0_review").explicit_imported_types==="number"&&J("target0_review").explicit_imported_types===1&&S.targets[0].explicit_imported_types===1);
 check("boolean-two-types",J("target1_review").explicit_imported_types===true&&J("target1_review").full_type_count===2&&S.targets[1].explicit_imported_types===2);
 check("width14-distinct-snapshot",S.targets[1].review_snapshot_commit==="feff7491c461ed26886d4c65133bf22b3d7ae7f8"&&S.targets[1].review_snapshot_commit!==S.targets[1].source_origin_commit&&B.snapshot1_source===B.target1_source&&B.snapshot1_audit===B.target1_audit);
 check("active-source-directory-two-only",equal(I.metadata.sources_tree.tree.filter(n=>n.type==="blob").map(n=>n.path).sort(),["ImportedAudit1.lean.txt","ImportedAudit2.lean.txt","SixteenNineSmallOldestForwardFourthProfile.lean.txt","TwoFourteenFourteenWidthFourteen.lean.txt"].sort())&&I.metadata.reviews_tree.tree.filter(n=>n.type==="blob").length===2);
 check("legacy-receiving-input",H(B.role_receiving_binding).bytes===1499&&H(B.role_receiving_binding).git_blob==="bbd59f55cc1a43209dca94aea7fd8742a52f2774"&&H(B["current_NATIVE119_RECEIVING_BINDING.json"]).git_blob==="62ebc9e3071427ad35a8b3efae002596dc7b7963");
 check("documented-data-correction",J("current_DATA_INPUT_NAME_CORRECTION.json").executed===false&&J("current_DATA_INPUT_NAME_CORRECTION.json").original_requests===0);
 const G=plan.groups[0],desc=JSON.parse(referenced(G.descriptor_origin)),caseO=J("extra_carrier_case"),members=desc.carrier.members;
 check("plan119to122",plan.groups.length===1&&plan.extra_provider_count===3&&plan.provider_count_before===119&&plan.provider_count_after===122&&plan.source_object_files_before===238&&plan.source_object_files_added===6&&plan.source_object_files_after===244);
 check("plan-exact-pins",pinEqual(H(B.role_base119_provider_union),plan.base_union_pin)&&pinEqual(H(B.role_complete_provider_union),plan.complete_union_pin)&&pinEqual(H(B.role_received_original_validator),plan.validator_pin));
 for(const[n,k]of [["PLAN_PIN","role_received_native119_three_restoration_plan"],["BASE_UNION_PIN","role_base119_provider_union"],["COMPLETE_UNION_PIN","role_complete_provider_union"],["VALIDATOR_PIN","role_received_original_validator"]])check("restorer-constant:"+n,pinEqual(pythonLiteral(newRest,n),H(B[k])));
 check("descriptor-fixed-group",desc.schema==="p196-verified-original-modules-receiving-v2"&&desc.status==="VERIFIED"&&desc.selected_member_count===24&&desc.original_stage_receipts===9&&equal(desc.module_order,plan.module_order));
 check("descriptor-process-boundary",desc.received_original_requests===1&&["accepted_proof_processes","native_processes","ref_mutations"].every(k=>desc[k]===0)&&Object.values(desc.canonical_keys).every(x=>x===null));
 check("original-authority",equal(desc.original,G.original)&&equal(desc.original,caseO.original)&&desc.original_source_packet_commit==="77c91587f6d053e1a0e923f1506034d53efc221d"&&equal(desc.original_partition,caseO.original_partition));
 check("whole-original-case",B.extra_carrier_case===B.role_received_native119_case_522094&&pinEqual(H(B.extra_carrier_case),desc.case_origin)&&pinEqual(H(B.extra_carrier_case),G.case_pin));
 check("original-context-count",caseO.original_old_module_count===119&&desc.historical_context_provider_count===119&&caseO.providers.length===3&&desc.accepted_records.length===3);
 const mr=Object.entries(members),expectedRoles=["dependency_context","run_identity","artifact_bindings",...plan.module_order.flatMap(m=>["source","object","audit","accepted_record","compile_receipt","replay_receipt","audit_receipt"].map(r=>m+"/"+r))];
 check("exact24-role-members",equal(mr.map(x=>x[0]).sort(),expectedRoles.sort())&&new Set(mr.map(x=>x[1].path)).size===24);
 const mt=new Map(I.metadata.carrier_members_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 check("actual24-carrier-leaves",!I.metadata.carrier_members_tree.truncated&&mt.size===24);
 for(const[name,o]of mr){
  const t=mt.get(o.original_member);check("carrier-leaf:"+name,!!t&&t.sha===o.git_blob&&t.size===o.bytes&&t.mode==="100644"&&o.commit===desc.carrier.commit&&o.path.endsWith("/members/"+o.original_member));
  if(!name.endsWith("/object"))check("ordinary-member:"+name,pinEqual(H(referenced(o)),o));
 }
 const total=G.descriptor_origin.bytes+mr.reduce((n,[,o])=>n+o.bytes,0),objects=mr.filter(([n])=>n.endsWith("/object")).map(([,o])=>o.bytes);
 check("transport-cap-feasibility",total===8721967&&total===plan.measured_selected_and_descriptor_bytes&&total<=16777216&&Math.max(...objects)===3289816&&objects.length===3);
 check("fixed-transport-caps",newRest.includes("MAX_OBJECT_BYTES = 3289816")&&newRest.includes("MAX_METADATA_BYTES = 1048576")&&newRest.includes("MAX_TOTAL_BYTES = 16777216")&&mr.filter(([n])=>!n.endsWith("/object")).every(([,o])=>o.bytes<=1048576));

 const context=JSON.parse(referenced(members.dependency_context)),baseBy=Object.fromEntries(U119.providers.map(r=>[r.module,r]));
 check("context119-whole",Object.keys(context.dependencies).length===119&&context.old_module_count===119&&context.source_object_files===238&&desc.dependency_context_sha256===members.dependency_context.sha256&&caseO.dependency_context_sha256===members.dependency_context.sha256);
 check("context119-pairs",Object.entries(context.dependencies).every(([m,p])=>baseBy[m]&&equal({source:p.source,object:p.object},pair(baseBy[m])))&&equal(caseO.expected_old_objects,Object.fromEntries(U119.providers.map(r=>[r.module,pair(r).object]))));
 const available=new Map(U119.providers.map(r=>[r.module,pair(r)]));let stageCount=0,fullCount=0;
 for(let i=0;i<3;i++){
  const m=plan.module_order[i],p=caseO.providers[i],u=U.providers[119+i],r=JSON.parse(referenced(members[m+"/accepted_record"])),src=referenced(members[m+"/source"]),aud=referenced(members[m+"/audit"]);
  check("new-provider:"+m,p.module===m&&u.module===m&&equal(pair(u),{source:desc.providers[m].source,object:desc.providers[m].object})&&equal(desc.providers[m].imports,p.imports)&&equal(u.imports,p.imports)&&u.accepted_key===null&&u.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
  check("accepted-record:"+m,equal(r,p.accepted_record)&&equal(r,desc.accepted_records[i])&&r.status==="STANDALONE_ACCEPTED_MODULE"&&r.source_bytes===u.source.bytes&&r.source_sha256===u.source.sha256&&equal(r.object,pair(u).object)&&r.canonical_replay_key===null&&r.trace===null);
  check("received-source-audit:"+m,H(src).sha256===p.source.sha256&&H(src).bytes===p.source.bytes&&H(aud).sha256===p.audit.sha256&&H(aud).bytes===p.audit.bytes);
  check("received-direct-pairs:"+m,p.imports.every(d=>d==="Std"||available.has(d)&&equal(available.get(d),p.direct_dependency_pins[d])));
  check("accepted-full-api:"+m,equal(desc.full_public_types[m],p.full_type)&&equal(p.full_type.endpoints,r.endpoints)&&r.explicit_imported_types===p.full_type.endpoints.length);fullCount+=r.endpoints.length;
  for(let j=0;j<3;j++){
   const kind=["compile","replay","audit"][j],o=members[m+"/"+kind+"_receipt"],b=referenced(o),s=JSON.parse(b),sr=r.stage_receipts[j];stageCount++;
   check("receipt:"+m+":"+kind,!Object.prototype.hasOwnProperty.call(s,"name")&&s.module===m&&s.kind===kind&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.timed_out===false&&s.interrupted===false&&s.warning_seen===false&&sr.status==="PASS"&&sr.sha256===H(b).sha256&&equal(s,p.saved_stage_records[j]));
   check("receipt-integrity:"+m+":"+kind,equal(s.source_hashes_before,s.source_hashes_after)&&s.dependency_context_sha256===members.dependency_context.sha256&&s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&s.aggregate_wall_seconds<=1200&&(kind==="compile"?s.object_hashes_before[m]===null&&equal(s.object_hashes_after[m],r.object):equal(s.object_hashes_before,s.object_hashes_after)&&equal(s.object_hashes_after[m],r.object)));
  }
  available.set(m,pair(u));
 }
 check("exact-nine-stages-four-types",stageCount===9&&fullCount===4);
 const M=J("role_origin_cache_manifest"),BM=J("baseline_19"),md=D.file_pairs[19],tree=new Map(I.metadata.cache_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 check("cache-cardinality",M.entries.length===441&&M.scope.addresses===441&&M.scope.original_commits===83&&M.scope.opaque_binary_entries===44&&M.scope.unread_saved_log_entries===16);
 check("actual441-cache-leaves",!I.metadata.cache_tree.truncated&&tree.size===441&&I.metadata.cache_tree.sha==="9b9e5cfdf7761509065aa30ffab0876a59e61289");
 for(const e of M.entries){const p=e.original_commit+"/"+e.original_path,t=tree.get(p);check("cache-leaf:"+p,!!t&&t.sha===e.expected.git_blob_sha1&&t.size===e.expected.bytes&&t.mode===e.expected.mode&&e.cache_path===M.cache_prefix+"/"+p);}
 const oldBy=new Map(BM.entries.map(e=>[e.original_commit+":"+e.original_path,e])),curBy=new Map(M.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 check("literal414-original-identities",BM.entries.length===414&&BM.entries.every(e=>equal({...e,cache_path:e.cache_path.replace(md.before_prefix,md.after_prefix)},curBy.get(e.original_commit+":"+e.original_path))));
 check("exact27-added-addresses",M.entries.filter(e=>!oldBy.has(e.original_commit+":"+e.original_path)).length===27&&md.added_entries.length===27&&md.added_entries.filter(e=>e.content_kind==="opaque_binary").length===3);
 check("exact83-origin-commits",Object.keys(M.original_api_commits).length===83&&new Set(M.entries.map(e=>e.original_commit)).size===83);
 for(const e of md.added_entries){
  let root=e.original_root_tree;const parts=[];let good=true;for(const f of e.original_path_chain){good=good&&f.parent_tree_sha===root;root=f.sha;parts.push(f.path);}
  check("new-origin-chain:"+e.original_path,good&&root===e.expected.git_blob_sha1&&parts.join("/")===e.original_path&&e.original_leaf.sha===e.expected.git_blob_sha1);
 }
 const cb=J("role_origin_cache_binding");
 check("cache-current-data-binding",cb.snapshot_commit==="8c6563eca4ea071b20012c5978d6c19091556c0b"&&cb.snapshot_tree===I.metadata.commits[cb.snapshot_commit].tree.sha&&cb.snapshot_cache_tree===I.metadata.cache_tree.sha&&pinEqual(H(B.role_origin_cache_manifest),cb.manifest_origin));
 check("cache-prefix-coupling",B.role_origin_cache_adapter.includes('CACHE_PREFIX.rsplit("/", 1)[0] + "/"')&&B.role_origin_cache_adapter.includes(I.prefix+"/origin-cache"));
 const grafts=J("role_original_graft_bindings").grafts,dir=new Map(I.metadata.current_directory.map(x=>[x.path,{sha:x.sha,size:x.bytes}])),gt=new Map(I.metadata.original_members_tree.tree.filter(x=>x.type==="blob").map(x=>["original-members/"+x.path,x]));
 check("graft-count111",grafts.length===111&&!I.metadata.original_members_tree.truncated);
 check("actual111-grafts",grafts.every(g=>{const t=gt.get(g.path)||dir.get(g.path);return t&&t.sha===g.git_blob&&t.size===g.bytes;}));
 const inherited=J("current_INHERITANCE.json").inherited_links,bd=new Map(I.metadata.baseline_directory.map(x=>[x.path,x]));
 check("inherited-links",inherited.every(r=>{const a=I.metadata.current_directory.find(x=>x.path===r.path),b=bd.get(r.path);return a&&b&&a.sha===r.sha&&b.sha===r.sha;}));
 const st=nm.stage,prepare=nb.prepare,init=nm.__init__,exe=nm.execute;
 check("strict-resource-globals",equal(pythonLiteral(ctl,"FLAGS"),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&/CAP\s*=\s*8\s*\*\s*1024\s*\*\*\s*3/.test(ctl)&&/BUDGET\s*=\s*1200/.test(ctl));
 check("same-object-three-stage",st.includes('command=[self.checker,"-v",module]')&&st.includes('assert after_object==before_object')&&st.includes('assert after_source==before_source')&&st.includes('assert not (CONTEXT/module_path(module,".olean")).exists()'));
 check("aggregate-time-and-fail-closed",st.includes('remaining=BUDGET-(time.monotonic()-self.started)')&&st.includes("os.killpg(process.pid,signal.SIGKILL)")&&st.includes("warning=bool")&&st.includes('assert passed, name+" failed; actual evidence retained"'));
 check("receipt-before-marker",st.indexOf('record("stages/"+name+".json",receipt)')<st.indexOf('json.dumps({"name":name,**receipt})'));
 check("new-restorer-data-only",!/^import .*\b(?:subprocess|urllib|requests)\b/m.test(newRest)&&!newRest.includes("subprocess.")&&!newRest.includes("urlopen(")&&newRest.includes("def restore(here, context, evidence, cache, base_result):"));
 check("restore119-then122",prepare.indexOf("restore_received_small_fourth.py")<prepare.indexOf("restore_received_native119_three.py")&&prepare.includes('restoration119={"status":"VERIFIED","provider_count":119,"source_object_files":238')&&prepare.includes("old119_snapshot")&&prepare.includes("len(old)==122"));
 check("new-result-rechecked-at-native-entry",init.includes("EXTRA_RECEIVED_NATIVE119_THREE_RESULT.json")&&init.includes("received_native119_three_restorer_sha256")&&init.includes("122")&&init.includes("244"));
 check("all-endpoint-axiom-guards",exe.includes("observed_axioms")&&nb.observed_axioms.includes("<=ALLOWED")&&ctl.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 check("workflow-resources",B.role_workflow.includes("timeout-minutes: 40")&&B.role_workflow.includes("ulimit -v 8388608")&&B.role_workflow.includes("timeout --signal=TERM --kill-after=10s 1200")&&B.role_workflow.includes("fetch-depth: 2"));

 const ar=J("author_PUBLICATION_READBACK.json");
 check("sealed-author-lineage",equal(I.metadata.author.parents.map(x=>x.sha),[I.binding])&&equal(I.metadata.author_final.parents.map(x=>x.sha),[I.metadata.author.sha]));
 check("author-current-source-binding",ar.source_core===I.core&&ar.source_identity_binding===I.binding&&ar.author_document_commit===I.metadata.author.sha);
 check("author-counters-separate",ar.author_reproduction.total_checks===1073&&ar.author_reproduction.failed===0&&ar.author_reproduction.source_api_delta_and_actual_role_checks===970&&ar.author_reproduction.actual_identity_binding_checks===14);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-r134-native122-current-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,scope:{old_providers:122,new_modules:2,endpoints:3,stages:6,prospective_graph:124},whole_references:Object.keys(I.references).length,role_count:64,input_pins:61,control_files:78,executable_inputs:69,cache_addresses:441,cache_origins:83,opaque_leaf_metadata_only:44,new_provider_members:24,received_stages:9,reversible_file_pairs:20,restorer_frames:40,native_executions:0,original_requests:0,opaque_body_reads:0,ref_mutations:0};
}
