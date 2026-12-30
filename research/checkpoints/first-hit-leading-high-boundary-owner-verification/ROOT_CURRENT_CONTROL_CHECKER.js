function reviewLeadingControls(d,H){
 const ck=[],check=(name,v)=>{ck.push({name,pass:!!v});if(!v)throw Error(name);},same=(a,b)=>H.canon(a)===H.canon(b);
 const textpin=(raw,pin)=>same(H.fingerprint(raw),pin);
 function patch(base,delta,reverse){let o=JSON.parse(JSON.stringify(base));const ops=reverse?[...delta.operations].reverse():delta.operations;
  for(const p of ops){if(!p.path.length)throw Error("Whole-root replacement forbidden");let at=o;for(const k of p.path.slice(0,-1))at=at[k];const k=p.path.at(-1),had=reverse?p.after_exists:p.before_exists,has=reverse?p.before_exists:p.after_exists,old=reverse?p.after:p.before,nw=reverse?p.before:p.after;const exists=Object.prototype.hasOwnProperty.call(at,k);if(exists!==had||(had&&!same(at[k],old)))throw Error("Delta context "+JSON.stringify(p.path));if(Array.isArray(at)){if(!has)at.splice(k,1);else if(!had)at.splice(k,0,structured(nw));else at[k]=structured(nw);}else if(!has)delete at[k];else at[k]=structured(nw);}
  for(const p of [...delta.orders].sort((a,b)=>b.path.length-a.path.length)){let at=o;for(const k of p.path)at=at[k];const order=reverse?p.before:p.after;if(order.length!==Object.keys(at).length||order.some(k=>!(k in at)))throw Error("Key order");const val=Object.fromEntries(order.map(k=>[k,at[k]]));if(!p.path.length)o=val;else{let parent=o;for(const k of p.path.slice(0,-1))parent=parent[k];parent[p.path.at(-1)]=val;}}return o;}
 function structured(v){return JSON.parse(JSON.stringify(v));}
 const files=d.files;
 for(const[n,f]of Object.entries(files))check("current carrier "+n,textpin(f.text,f.pin));
 const ed=JSON.parse(files["EXACT_EXECUTABLE_DELTA.json"].text),md=JSON.parse(d.metadata_delta),back={};
 for(const[name,raw]of[["runner",files["HOSTED_RUNNER.py"].text],["workflow",files["WORKFLOW.yml"].text]]){const delta=ed[name];let old=raw;for(const g of [...delta.groups].reverse()){const n=old.split(g.new_text).length-1;check(name+" exact inverse context "+g.label,n===g.occurrences);old=old.split(g.new_text).join(g.old_text);}check(name+" reconstructed admitted baseline",textpin(old,delta.baseline));let round=old;for(const g of delta.groups){if(round.split(g.old_text).length-1!==g.occurrences)throw Error("Forward context");round=round.split(g.old_text).join(g.new_text);}check(name+" whole forward exact",round===raw);back[name]=old;}
 check("reviewed executable delta inventory",ed.runner.groups.length===19&&ed.workflow.groups.length===9);
 check("actual admitted297 runner",H.fingerprint(back.runner).git_blob_sha1==="0f094c5a39fd79beb81955a4e25485a8ba0b3023");
 check("actual admitted297 workflow",H.fingerprint(back.workflow).git_blob_sha1==="0fd609cc1db9ed4710bd2f12b22c01d5cf367d11");
 for(const delta of md.metadata){const now=d[delta.name],o=JSON.parse(now),old=patch(o,delta,true),raw=JSON.stringify(old,null,2)+"\n";check(delta.name+" exact baseline hash from structured inverse",textpin(raw,delta.baseline));check(delta.name+" current hash",textpin(now,delta.current));check(delta.name+" forward exact",JSON.stringify(patch(old,delta,false),null,2)+"\n"===now);back[delta.name]=old;}
 const t=JSON.parse(d.template),m=JSON.parse(d.manifest),id=JSON.parse(d.identities),c=JSON.parse(d.closure),install=JSON.parse(d.installation),target=d.targets[0],add=d.addon,p=d.source_peer;
 check("all184 donor carriers literal",same(m.objects.slice(0,184),back.manifest.objects));
 check("only admitted297 carrier appended",m.objects.length===185&&same(m.objects[184],add.carrier));
 check("all200 donor identities literal",same(id.objects.slice(0,200),back.identities.objects));
 check("only admitted297 identity appended",id.objects.length===201&&same(id.objects[200],add.identity));
 check("all three archive records literal",same(m.archives,back.manifest.archives)&&Object.keys(m.archives).length===3);
 check("correct appended accepted imports",same(m.accepted_imports,{...back.manifest.accepted_imports,...add.accepted_imports}));
 check("actual parent admission exact",H.fingerprint(d.admission_text).git_blob_sha1==="441a5eb505c37da1dd5c7fb7bedbcb919f9c4fa7"&&d.admission.actual.conclusion==="success"&&d.admission.actual.run_id===52858348567);
 check("parent current source and object bound",d.admission.source.git_blob_sha1==="aa9dc4bf06d5c9c1d9ef7dae8cb43037cea30988"&&add.identity.git_blob_sha1==="f40ac243a96ac441e3ab904d84075740b1ab5023"&&add.carrier.parts.length===8);
 check("providers unique complete",new Set(m.objects.map(x=>x.module)).size===185&&m.unresolved.length===0&&id.unresolved.length===0&&m.complete&&id.complete);
 check("92 parts and exact decoded bytes",m.objects.reduce((a,x)=>a+x.parts.length,0)===92&&m.objects.reduce((a,x)=>a+x.expected_object.bytes,0)===142292744);
 check("all138 original archive members retained",m.objects.filter(x=>x.archive_id).length===138);
 check("one target185 providers",d.targets.length===1&&target.module==="OneEightLow111FirstHitLeadingHighBoundaryCore"&&target.provider_scope.accepted===185&&target.provider_scope.targets===1);
 check("source pin current",H.fingerprint(d.source).git_blob_sha1===target.source_git_sha1&&same([H.fingerprint(d.source).bytes,H.fingerprint(d.source).sha256],target.source_pin));
 check("full audit pin current",H.fingerprint(d.audit).git_blob_sha1===target.audit_git_sha1&&same([H.fingerprint(d.audit).bytes,H.fingerprint(d.audit).sha256],target.audit_pin));
 check("genuine source peer exact",same(H.fingerprint(d.source_peer_text),t.current_source_authority.source_peer)&&p.decision==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&p.comparisons===140&&p.independent_assessments===18);
 check("peer binds exact candidate and complete audit",same(p.source,H.fingerprint(d.source))&&same(p.full_audit,H.fingerprint(d.audit)));
 check("source command inventory exact",same(d.source.match(/^#.+$/gm),target.source_commands)&&target.source_commands.length===4);
 check("audit command inventory exact",same(d.audit.match(/^#.+$/gm),target.audit_commands)&&target.audit_commands.length===4&&target.literal_declarations===2);
 check("full literal public interfaces retained",same(t.current_source_authority.public_arities,[10,1])&&same(t.current_source_authority.full_literal_arities,[10,1]));
 const declaredImports=d.source.match(/^import (.+)$/gm).map(x=>x.slice(7));check("import target only admitted parent",same(declaredImports,["OneEightLow111FirstHitOddHighNineCorridorCore"]));
 check("resources unchanged",same(t.limits,back.template.limits)&&t.runner_budget_seconds===750&&t.limits.wall_seconds===600);
 check("mandatory three native gates unchanged",same(t.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&same(t.required_leaf_actions,back.template.required_leaf_actions));
 check("disabled fresh authority",!t.enabled&&["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation"].every(k=>t[k]===null));
 check("no inherited native claim",t.current_target_attempt_status==="DISABLED_NEW_SOURCE_NATIVE_UNENTERED"&&install.ACT===null&&t.current_admitted297_donor.charged_to_current_target===false);
 check("permanent source key exact",t.claim_path.endsWith("/"+target.source_pin[1]+".json")&&t.activation_path.endsWith("/"+target.source_pin[1]+".json"));
 check("fixed runner workflow hashes",H.fingerprint(d.runner).sha256===t.approved_runner_sha256&&H.fingerprint(d.workflow).sha256===t.approved_workflow_sha256);
 check("manifest and identities hashes bound",same(t.closed_manifest,H.fingerprint(d.manifest))&&same(t.complete_historical_identities,H.fingerprint(d.identities)));
 const pmap=new Map(install.operative_files.map(f=>[f.role,f]));check("complete ten-file physical installation",pmap.size===10&&install.operative_files.length===10);
 for(const[role,raw]of[["source",d.source],["audit",d.audit],["source_peer",d.source_peer_text],["standard_runtime",d.standard],["runner",d.runner],["workflow",d.workflow],["template",d.template],["identities",d.identities],["manifest",d.manifest],["operative_workflow_alias",d.workflow]])check("physical exact "+role,pmap.get(role).git_blob_sha1===H.fingerprint(raw).git_blob_sha1);
 check("standard required physical alias",pmap.get("standard_runtime").path===install.root+"/STANDARD_LIBRARY_PINS.json");
 check("audit alias exact original bytes",pmap.get("audit").path.endsWith(target.module+"Audit.lean.txt")&&pmap.get("audit").origin.path.endsWith(target.module+"LiteralAudit.lean.txt")&&pmap.get("audit").origin.blob_sha===target.audit_git_sha1);
 check("genuine independent source/control roles",t.current_source_authority.source_reviewer==="/root/uniform_gluing"&&t.current_source_authority.current_control_author==="/root/cap_continuation");
 check("no provider execution or repeated proof credit",t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0&&t.provider_restoration.new_provider_mathematical_credit===0&&c.provider_compile===0&&c.provider_replay===0);
 return {schema:"P196_ROOT_CURRENT_LEADING_BOUNDARY_CONTROL_CHECKS_V1",status:"PASS",checks:ck,count:ck.length,baseline_pins:{runner:H.fingerprint(back.runner),workflow:H.fingerprint(back.workflow)},current_target:target.module,executions:{native:0,providers:0,prior_source_suites:0,author_control_suite_repeats:0}};
}