// Independent exact OuterOne/Global control adaptation review; no native or original acquisition.
function pinText(text,U,G){const bytes=U.utf8encode(text),g=G.gitCreate(bytes.length);G.update(g,bytes);return {bytes:bytes.length,sha256:U.sha256(bytes),git_blob:G.finish(g)};}
function pythonRegions(text){
 const lines=text.split("\n"),offsets=[];let p=0;for(const l of lines){offsets.push(p);p+=l.length+1;}
 const entries=[],stack=[];
 for(let i=0;i<lines.length;i++){
  const m=lines[i].match(/^([ ]*)(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/);if(!m)continue;
  const indent=m[1].length;while(stack.length&&stack[stack.length-1].indent>=indent)stack.pop();
  const name=[...stack.map(x=>x.name),m[3]].join(".");
  entries.push({name,short_name:m[3],kind:m[2],indent,start:offsets[i],line:i+1});stack.push({indent,name:m[3]});
 }
 return entries.map((e,j)=>{const next=entries.slice(j+1).find(x=>x.indent<=e.indent);let end=next?next.start:text.length;
  if(!next&&e.indent===0){const guard=text.indexOf("\nif __name__",e.start);if(guard>=0)end=guard+1;}
  return {...e,end,body:text.slice(e.start,end)};
 });
}

function verifyControlPacket(I,H,pythonRegions){
 const checks=[],details={};
 const check=(id,ok,detail)=>{checks.push({id,status:ok?"PASS":"FAIL",detail});};
 const C=x=>JSON.stringify((function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v})(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const equal=(a,b)=>C(a)===C(b),pin=H.pin,rec=(side,n)=>I[side][n],raw=(side,n)=>rec(side,n).content,J=(side,n)=>JSON.parse(raw(side,n));
 const match=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const cfg=I.cfg,s=J("current","scope.json"),contract=J("current","CONTROL_REVIEW_CONTRACT.json"),project=J("current","PROJECT_CLOSURE.json"),inventory=J("current","FULL_TYPE_INVENTORY.json"),delta=J("current","CONTROL_DELTA.json"),fb=J("current","FUNCTION_BINDINGS.json"),md=J("current","METADATA_DELTA.json"),fd=J("current","FINAL_BINDING_DELTA.json"),prep=J("current","PREPARATION_MANIFEST.json"),receipt=J("current","PUBLICATION_READBACK.json"),basePeer=J("baseline","COMBINED_REVIEW.json");
 const ctrl=raw("current",cfg.controller),baseCtrl=raw("baseline","prepare_oldest_prefix_gate.py"),wf=raw("current",cfg.workflow),baseWf=raw("baseline","research-serotine95-oldest-prefix.yml.txt");
 for(const side of ["current","baseline","core"]){
   for(const [n,r] of Object.entries(I[side]))check("actual-file.git."+side+"."+n,pin(r.content).git_blob===r.sha,{bytes:pin(r.content).bytes,git_blob:r.sha,complete_text:true});
 }
 check("baseline.actual-reviewed-engine",basePeer.reviewed_commit==="24dea1e455ba178352a615be8de9c4db086b2b3a"&&basePeer.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&basePeer.checks_failed===0&&basePeer.blockers.length===0,"Genuine historical differential control review; no current approval inferred.");
 const roleNames={controller:cfg.controller,original_provider:"original_provider.py",workflow:cfg.workflow,project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json"};
 const baseNames={...roleNames,controller:"prepare_oldest_prefix_gate.py",workflow:"research-serotine95-oldest-prefix.yml.txt"};
 for(const [role,n] of Object.entries(baseNames))check("baseline.role."+role,match(pin(raw("baseline",n)),basePeer[role]),"Actual accepted-engine bytes match the genuine baseline role.");
 for(const [n,b] of [["baseline/COMBINED_CONTROL_REVIEW.json","COMBINED_REVIEW.json"],["baseline/prepare_oldest_prefix_gate.py","prepare_oldest_prefix_gate.py"],["baseline/research-serotine95-oldest-prefix.yml.txt","research-serotine95-oldest-prefix.yml.txt"]])check("baseline.local-copy."+n,raw("current",n)===raw("baseline",b),"Complete local historical copy is exact.");
 function applyText(input,patches,reverse,label){
   let out=input;
   for(const p of reverse?[...patches].reverse():patches){
     const a=reverse?p.after:p.before,b=reverse?p.before:p.after,count=out.split(a).length-1;
     check(label+"."+p.ordinal,count===p.occurrences,{label:p.label,actual_occurrences:count,expected_occurrences:p.occurrences,direction:reverse?"inverse":"forward"});
     out=out.split(a).join(b);
   }return out;
 }
 for(const [label,b,n,count] of [["controller",baseCtrl,ctrl,32],["workflow",baseWf,wf,5]]){
   const d=delta[label];
   check("delta."+label+".count",d.patches.length===count&&d.patches.every((x,i)=>x.ordinal===i+1),"Complete ordered substitution inventory.");
   check("delta."+label+".before-pin",match(pin(b),d.before),"Actual baseline whole-text bytes.");
   check("delta."+label+".after-pin",match(pin(n),d.after),"Actual current whole-text bytes.");
   check("delta."+label+".forward-whole",applyText(b,d.patches,false,label+".forward")===n,"Whole current file reconstructed without an unrecorded edit.");
   check("delta."+label+".inverse-whole",applyText(n,d.patches,true,label+".inverse")===b,"Whole accepted baseline recovered.");
 }
 const br=pythonRegions(baseCtrl),nr=pythonRegions(ctrl),bm=Object.fromEntries(br.map(x=>[x.name,x])),nm=Object.fromEntries(nr.map(x=>[x.name,x]));
 const changed=["load_scope","bind_control_review","preflight","NativeGate.execute","collect"];
 check("regions.inventory",equal(br.map(x=>x.name),nr.map(x=>x.name))&&br.length===35,"32 author callable regions plus class container and two nested stage closures.");
 for(const b of br){const n=nm[b.name],expect=changed.includes(b.name)||b.name==="NativeGate";check("regions.whole."+b.name,(b.body===n.body)===!expect,{same:b.body===n.body,before:pin(b.body),after:pin(n.body),class_container:b.name==="NativeGate"});}
 for(const r of fb.regions)check("author-region.binding."+r.name,match(pin(bm[r.name].body),r.before)&&match(pin(nm[r.name].body),r.after)&&r.unchanged===(bm[r.name].body===nm[r.name].body),"Independent region boundaries and both whole-region digests match.");
 check("regions.author-counts",fb.regions.length===32&&fb.unchanged_count===27&&fb.changed_count===5&&equal(fb.changed_regions,changed),"Exactly five selection/cardinality callables change.");
 const capStrings=['CAP=8*1024**3','BUDGET=1200','FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'];
 for(const t of capStrings)check("resources.controller."+t,baseCtrl.includes(t)&&ctrl.includes(t),"Unchanged accepted resource and strict compiler flags.");
 for(const t of ["ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200","timeout --signal=TERM --kill-after=10s 1200","timeout-minutes: 40",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"','KERNEL_REPLAY_BATCH_SIZE: "1"'])check("resources.workflow."+t,baseWf.includes(t)&&wf.includes(t),"Unchanged hard resource cap.");
 check("native.fail-stop",nm["NativeGate.stage"].body.includes('assert passed, name+" failed; actual evidence retained"'),"Any native stage failure stops subsequent proof work.");
 const ex=nm["NativeGate.execute"].body;
 check("native.stage-order",ex.indexOf('self.stage(index,"compile",target)')<ex.indexOf('self.stage(index,"replay",target)')&&ex.indexOf('self.stage(index,"replay",target)')<ex.indexOf('self.stage(index,"audit",target)'),"Strict compile, official same-object replay, full imported audit.");
 check("native.OuterOne-before-Global",nm["NativeGate.direct_dependencies"].body.includes('assert module in self.accepted, "new import has not completed its own expanded audit"')&&ex.indexOf('self.stage(index,"audit",target)')<ex.indexOf("self.accepted[module]=accepted"),"A produced OuterOne object is unusable by Global until its full audit succeeds.");
 check("native.full-endpoint-equality",ex.includes('assert set(compile_axioms)==set(target["endpoints"])')&&ex.includes('assert set(audit_axioms)==set(target["endpoints"])')&&ex.includes("assert audit_axioms==compile_axioms"),"Both stages cover exactly the selected endpoint set.");
 check("native.all-cohort-counts",ex.includes("assert len(self.receipts)==6 and len(self.accepted)==2")&&ex.includes('"endpoint_count":6,"explicit_imported_types":6')&&ex.includes('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6'),"No partial cohort is represented as all-target acceptance.");
 check("native.partial-receipt",ex.includes('record("accepted-modules/"+module+".json",accepted)')&&nm.execute.body.includes('"completed_modules":list(gate.accepted),"produced_objects":gate.produced'),"Partial acceptance and failed/unattempted modules remain separately recorded.");
 check("native.collect-all-audits",nm.collect.body.includes("for index in range(1,3):"),"Both actual imported audits are collected.");
 check("scope.fixed-cardinality",s.targets.length===2&&s.new_module_count===2&&s.new_endpoint_count===6&&s.new_native_stages===6&&s.old_module_count===1&&equal(s.targets.map(t=>t.endpoints.length),[4,2]),"Two new modules, six endpoints, six stages, one accepted import.");
 check("scope.exact-order",equal(s.targets.map(x=>x.module),I.expected_targets.map(x=>x.module)),"OuterOne then Global fixed order.");
 for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])check("scope.zero."+k,s[k]===0,"No accepted proof or tool rebuilding.");
 check("scope.inactive",s.status==="UNFROZEN"&&s.source_commit===cfg.core&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null,"Exact source snapshot bound; approval and activation remain unset.");
 check("scope.no-canonical-replay",s.canonical_verifier_invoked===false&&s.pending119_dependencies.length===0&&s.target_sources_unchanged===true&&s.authentic_original_receipt_binding===true,"Existing standalone provenance scope retained.");
 check("descriptor.current",H.sha256(C(s.targets))===cfg.descriptor&&ctrl.includes('TARGET_DESCRIPTOR_SHA="'+cfg.descriptor+'"')&&contract.target_descriptor_sha256===cfg.descriptor,"Sorted ASCII JSON descriptor independently recomputed.");
 const oldp=J("baseline","PROJECT_CLOSURE.json");
 check("project.old-input-exact",equal(project.old_modules,oldp.old_modules)&&project.old_modules.length===1,"Same accepted Foundation source, object, trace and original replay key.");
 check("project.exact-order",equal(project.project_order,["P196.Foundations.LychrelDigitSums",...I.expected_targets.map(x=>x.module)]),"One old node followed by OuterOne then Global.");
 check("project.exact-edges",equal(project.new_modules,s.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&equal(Object.keys(project.project_edges),project.project_order)&&project.project_edges["P196.Foundations.LychrelDigitSums"].length===0&&s.targets.every(t=>equal(project.project_edges[t.module],t.imports)),"Current DAG contains exactly Foundation, OuterOne and Global.");
 check("project.no-extra-replay",project.native_reexecution_of_old===0&&project.unselected_dependencies.length===0&&equal(project.standard_modules,["Std"]),"No unselected proof module is restored.");
 for(const n of ["INTAKE.json","ORIGINAL_GIT_BINDINGS.json"])check("original.metadata-exact."+n,raw("current",n)===raw("baseline",n),"Complete metadata bytes preserved.");
 const graftNames=["original-foundation-acceptance.json","original92-actual-evidence.tar.gz","original92_SHA256SUMS.json","original_provider.py","minimal-dependency-closure.json"];
 for(const n of graftNames){const b=I.baseline_directory.find(x=>x.name===n),a=I.current_directory.find(x=>x.name===n);check("original.metadata-only."+n,!!a&&!!b&&a.sha===b.sha&&a.size===b.size,{same_git_object:a?.sha,bytes:a?.size,body_acquired_in_this_review:false,provider_source_previously_read:n==="original_provider.py"});}
 for(const [role,n] of Object.entries(roleNames)){
   const actual=n==="original_provider.py"?pin(raw("baseline",n)):pin(raw("current",n)),d=I.current_directory.find(x=>x.name===n);
   check("contract.role."+role,contract.roles[role].path===cfg.prefix+"/"+n&&match(actual,contract.roles[role])&&d.sha===actual.git_blob&&d.size===actual.bytes,"Actual whole-text pin plus current Git entry. Provider source reuses the authenticated identical baseline blob.");
 }
 check("contract.schema",contract.required_schema==="p196-r126-outer-one-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING","Current required parser schema and status.");
 check("contract.snapshot",contract.reviewed_commit===cfg.core&&contract.source_snapshot===cfg.core&&prep.source_snapshot===cfg.core&&prep.reviewed_commit===cfg.core,"The declared immutable executable core is the reviewed/source snapshot; final metadata is bound separately.");
 check("contract.scope",contract.new_module_count===2&&contract.new_endpoint_count===6&&contract.new_native_stages===6&&contract.old_module_count===1&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0,"Exact required fields retained.");
 const inputMatch=ctrl.match(/INPUT_PINS=(\{[\s\S]*?\n\})\n/);let ips=inputMatch?JSON.parse(inputMatch[1].trim()):null;
 check("input-pins.present",!!ips,"Actual controller constant parsed as data, not executed.");
 if(ips)for(const [n,p] of Object.entries(ips)){const a=pin(raw("current",n));check("input-pin."+n,a.bytes===p.bytes&&a.sha256===p.sha256,"Actual executable input digest.");}
 details.changed_regions=changed;details.own_region_count=35;details.source_snapshot=cfg.core;details.descriptor=H.sha256(C(s.targets));
 return {checks,details,scope:s,contract,project,inventory,metadata_delta:md,final_delta:fd,preparation:prep,receipt,regions:nm,canonical:C,equal,match};
}
function verifyBindings(I,H,A){
 const checks=[],check=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const {equal,match}=A,cfg=I.cfg,s=A.scope,inv=A.inventory,pin=H.pin,raw=(side,n)=>I[side][n].content,J=(side,n)=>JSON.parse(raw(side,n)),typeDetails=[];
 const pairs=J("current","ACTUAL_SOURCE_PAIR_BINDINGS.json").pairs;
 for(let i=0;i<2;i++){
   const t=s.targets[i],e=I.expected_targets[i],orig=I.expected[e.name],local=role=>t[role+"_path"].slice(cfg.prefix.length+1);
   check("target."+i+".identity",t.module===e.module&&equal(t.endpoints,e.endpoints)&&equal(t.imports,e.imports)&&t.explicit_imported_types===e.endpoints.length&&t.source_or_audit_edited===false,"Exact selected API, import order and unchanged-pair flag.");
   for(const role of ["source","audit"]){
     const text=raw("current",local(role)),p=pin(text),er=e[role];
     check("target."+i+"."+role+".whole",text===orig[role].content,"Complete local text equals the independently reviewed original pair.");
     check("target."+i+"."+role+".pins",match(p,er)&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob===t[role+"_git_blob"],"Bytes, SHA-256 and Git object match.");
     check("target."+i+"."+role+".origin",t[role+"_origin_commit"]===er.commit&&t[role+"_origin_path"]===er.path,"Both source and audit bind the actual immutable paired origin.");
   }
   const rp=t.original_source_review,rt=raw("current",rp.local_file),r=JSON.parse(rt);
   check("target."+i+".peer-whole",rt===orig.peer.content&&match(pin(rt),e.review)&&match(pin(rt),rp)&&rp.commit===e.review.commit&&rp.path===e.review.path,"Genuine source report copied unchanged with exact immutable origin.");
   check("target."+i+".peer-contract",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===e.source.commit&&r.native_acceptance===false&&r.checks_failed===0&&r.blockers.length===0&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,"Source/API review is complete; native acceptance remains pending.");
   for(const role of ["source","audit"])check("target."+i+".peer-role."+role,r[role].commit===e[role].commit&&r[role].path===e[role].path&&match(pin(orig[role].content),r[role]),"Actual reviewer role binds the selected exact input.");
   const source=raw("current",local("source")),audit=raw("current",local("audit"));
   const pub=[...source.matchAll(/^theorem ([A-Za-z_][A-Za-z0-9_]*)([\s\S]*?)(?=:= by)/gm)],examples=[...audit.matchAll(/^example\b([\s\S]*?)(?=:= by)/gm)];
   check("target."+i+".public-inventory",pub.length===e.endpoints.length&&equal(pub.map(x=>e.module+"."+x[1]),e.endpoints)&&examples.length===pub.length,"Every selected theorem has one full imported example.");
   check("target."+i+".imports",equal([...source.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),e.imports)&&equal([...audit.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),[e.module]),"Only the selected imports appear.");
   for(let j=0;j<pub.length;j++){
     const ep=e.endpoints[j],p=pub[j][2],a=examples[j][1];
     check("full-type."+ep,p.trim()===a.trim()&&p.trim()===e.full_public_types[ep]&&a.trim()===e.full_expanded_types[ep]&&p.trim()===r.full_public_types[ep]&&a.trim()===r.full_expanded_types[ep]&&p===inv.modules[i].raw_public_types[ep]&&a===inv.modules[i].raw_expanded_types[ep]&&p.trim()===inv.modules[i].full_public_types[ep]&&a.trim()===inv.modules[i].full_expanded_types[ep],"Complete types match the unchanged outer-whitespace-trimming parser; raw source and audit spans are separately authenticated against their own inventory fields.");
     typeDetails.push({endpoint:ep,raw_source_type_bytes:pin(p).bytes,raw_audit_type_bytes:pin(a).bytes,raw_source_equals_audit:p===a,trimmed_type_bytes:pin(p.trim()).bytes,raw_source_type_sha256:pin(p).sha256,raw_audit_type_sha256:pin(a).sha256});
   }
   check("target."+i+".axiom-selection",equal(t.source_axiom_resolved_endpoints,e.endpoints)&&equal(t.audit_axiom_commands,e.endpoints)&&t.source_axiom_namespace===e.module,"All source and imported axiom endpoints are selected.");
   const pb=pairs[i];
   check("target."+i+".pair-document",pb.module===e.module&&pb.pair===e.source.commit&&match(pin(source),pb.source)&&match(pin(audit),pb.audit)&&equal(pb.full_public_types,e.full_public_types)&&equal(pb.full_expanded_types,e.full_expanded_types)&&equal(pb.genuine_peer,rp),"Actual pair document matches the two exact selected inputs.");
 }
 function patch(start,patches,reverse){
   const out=JSON.parse(JSON.stringify(start));let guards=true;
   for(const p of reverse?[...patches].reverse():patches){
     const bp=reverse?p.after_present:p.before_present,ap=reverse?p.before_present:p.after_present,bv=reverse?p.after:p.before,av=reverse?p.before:p.after;
     let node=out;for(const key of p.path.slice(0,-1))node=node[key];const key=p.path[p.path.length-1],present=Object.prototype.hasOwnProperty.call(node,key);
     guards=guards&&present===bp&&(!bp||equal(node[key],bv));if(ap)node[key]=JSON.parse(JSON.stringify(av));else delete node[key];
   }return {out,guards};
 }
 for(const [n,d] of Object.entries(A.metadata_delta.files)){
   const before=J("baseline",n),after=n==="scope.json"?J("core",n):J("current",n),f=patch(before,d.patches,false),r=patch(after,d.patches,true);
   check("metadata."+n+".actual-values",equal(before,d.before)&&equal(after,d.after),"Complete delta endpoints match actual independently fetched JSON.");
   check("metadata."+n+".forward-inverse",f.guards&&r.guards&&equal(f.out,after)&&equal(r.out,before),{patches:d.patches.length,all_preconditions_checked:true});
 }
 const finalNames=["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json"];
 check("binding.inventory",equal(A.final_delta.files.map(x=>x.path.slice(cfg.prefix.length+1)),finalNames)&&A.final_delta.files.reduce((n,x)=>n+x.patches.length,0)===11,"Five documentary changes with eleven field substitutions.");
 for(const d of A.final_delta.files){
   const n=d.path.slice(cfg.prefix.length+1),bt=raw("core",n),at=raw("current",n),before=JSON.parse(bt),after=JSON.parse(at),f=patch(before,d.patches,false),r=patch(after,d.patches,true);
   check("binding."+n+".raw-pins",match(pin(bt),d.before)&&match(pin(at),d.after)&&equal(before,d.before_value)&&equal(after,d.after_value),"Full actual before/after bytes and JSON values authenticate both endpoints.");
   check("binding."+n+".forward-inverse",f.guards&&r.guards&&equal(f.out,after)&&equal(r.out,before),"All guarded forward/inverse patches recover complete actual metadata.");
 }
 const bc=I.comparisons.baseline_core_compare,cb=I.comparisons.core_binding_compare,bf=I.comparisons.binding_final_compare;
 check("lineage.baseline-core",bc.status==="ahead"&&bc.behind_by===0&&bc.merge_base_commit.sha===cfg.baseline&&bc.files.length===38&&bc.files.every(x=>x.status==="added"&&x.filename.startsWith(cfg.prefix+"/")&&!Object.prototype.hasOwnProperty.call(x,"patch")),"Compact compare metadata only: exactly 38 added packet paths; no original blob bodies.");
 const ec=finalNames.map(n=>[cfg.prefix+"/"+n,"modified"]).concat([["CORE_READBACK_RECEIPT.json","added"],["FINAL_BINDING_DELTA.json","added"]].map(([n,st])=>[cfg.prefix+"/"+n,st])).sort((a,b)=>a[0].localeCompare(b[0]));
 check("lineage.core-binding",cb.ahead_by===1&&cb.behind_by===0&&equal(cb.files.map(x=>[x.filename,x.status]).sort((a,b)=>a[0].localeCompare(b[0])),ec),"Exactly five documentary modifications and two added documents.");
 check("lineage.binding-final",bf.ahead_by===1&&bf.behind_by===0&&bf.files.length===1&&bf.files[0].filename===cfg.prefix+"/PUBLICATION_READBACK.json"&&bf.files[0].status==="added","Final child adds only the publication receipt.");
 check("lineage.parents",I.git.binding_git.parents.length===1&&I.git.binding_git.parents[0].sha===cfg.core&&I.git.final_git.parents.length===1&&I.git.final_git.parents[0].sha===cfg.binding,"Immutable core/binding/final parent chain.");
 check("lineage.inactive",bc.files.concat(cb.files,bf.files).every(x=>!x.filename.startsWith(".github/workflows/")),"Preparation introduces no active native workflow.");
 check("readback.final-binding",A.receipt.source_snapshot===cfg.core&&A.receipt.documentary_snapshot===cfg.binding&&A.receipt.scope_status==="UNFROZEN"&&A.receipt.root_control_review===null&&A.receipt.independent_control_review===null&&A.receipt.activation_base===null,"Publication receipt accurately preserves pending approvals.");
 return {checks,type_details:typeDetails,metadata_patch_counts:Object.fromEntries(Object.entries(A.metadata_delta.files).map(([n,d])=>[n,d.patches.length])),final_binding_patch_count:11,original_archive_and_receipt_body_reads:0};
}
function runIndependentControlReview(input,U,G){
 const H={pin:s=>pinText(s,U,G),sha256:s=>U.sha256(U.utf8encode(s))};
 const a=verifyControlPacket(input,H,pythonRegions),b=verifyBindings(input,H,a),checks=[...a.checks,...b.checks];
 return {checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,type_details:b.type_details,metadata_patch_counts:b.metadata_patch_counts,final_binding_patch_count:b.final_binding_patch_count};
}
