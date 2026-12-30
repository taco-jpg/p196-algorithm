function review244Early(c,H){
  const rows=[];const canon=x=>H.canon(x);
  const add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(name,a,b)=>add(name,canon(a)===canon(b),canon(a)===canon(b)?null:{actual:a,expected:b});
  const count=(s,x)=>x?s.split(x).length-1:0;
  const bind=(name,body,pin)=>{const p=H.fingerprint(body);eq(name,{bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1},{bytes:pin.bytes,sha256:pin.sha256,git_blob_sha1:pin.git_blob_sha1});};
  for(const [name,body,pin] of c.bindings)bind("whole immutable "+name,body,pin);
  const d=c.delta;
  eq("15 current runner groups",d.runner_groups.length,15);
  eq("10 current workflow groups",d.workflow_groups.length,10);
  for(const [label,base,cur,groups] of [["runner",c.baselineRunner,c.runner,d.runner_groups],["workflow",c.baselineWorkflow,c.workflow,d.workflow_groups]]){
    let forward=base;
    for(const [i,g] of groups.entries()){const n=g.occurrences??g.expected_occurrences??1;add(label+" forward anchor "+(i+1),count(forward,g.before)===n,{name:g.name,count:count(forward,g.before),expected:n});forward=forward.split(g.before).join(g.after);}
    eq(label+" complete forward bytes",forward,cur);
    let inverse=cur;
    for(const [i,g] of [...groups].reverse().entries()){const n=g.occurrences??g.expected_occurrences??1;add(label+" inverse anchor "+(groups.length-i),count(inverse,g.after)===n,{name:g.name,count:count(inverse,g.after),expected:n});inverse=inverse.split(g.after).join(g.before);}
    eq(label+" complete inverse bytes",inverse,base);
  }
  eq("actual executed original242 baseline head",d.baseline_head,"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7");
  eq("actual original baseline runner Git",H.fingerprint(c.baselineRunner).git_blob_sha1,"cd5dc8ce3aff089082f9a3e672a65baa7c1183ce");
  eq("actual original baseline workflow Git",H.fingerprint(c.baselineWorkflow).git_blob_sha1,"93873fc7c9128f266f414b3a9190773b04478f86");
  const dataLine=(s,k)=>{const line=s.split("\n").find(x=>x.startsWith(k+" = "));if(!line)throw new Error("Missing fixed data line "+k);return JSON.parse(line.slice(k.length+3));};
  const targets=dataLine(c.runner,"TARGETS"),selected=dataLine(c.runner,"SELECTED_PROVIDERS"),oldSelected=dataLine(c.baselineRunner,"SELECTED_PROVIDERS"),t=targets[0];
  eq("sole244 target",targets.map(x=>x.module),["OneEightLow111FourBaseTwoLowerOne"]);
  eq("only new provider is admitted242",selected,[...oldSelected,"OneEightLow111FourLowerFiniteExit"]);
  eq("actual38 selected unique",new Set(selected).size,38);
  add("selected244 target excluded",!selected.includes(t.module));
  const sp=H.fingerprint(c.source),ap=H.fingerprint(c.audit);
  eq("current source exact bytes/SHA",t.source_pin,[sp.bytes,sp.sha256]);eq("current source exact Git",t.source_git_sha1,sp.git_blob_sha1);
  eq("full audit exact bytes/SHA",t.audit_pin,[ap.bytes,ap.sha256]);eq("full audit exact Git",t.audit_git_sha1,ap.git_blob_sha1);
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const commands=s=>s.split(/\r?\n/).filter(x=>x.trimStart().startsWith("#"));
  eq("source sole actual direct import",imports(c.source),["OneEightLow111FourLowerFiniteExit"]);
  eq("runner source import specification",t.source_imports,imports(c.source));
  eq("full audit target import",t.audit_imports,imports(c.audit));
  eq("four exact source commands",t.source_commands,commands(c.source));
  eq("four exact full audit commands",t.audit_commands,commands(c.audit));
  eq("source command count",t.source_commands.length,4);eq("audit command count",t.audit_commands.length,4);
  eq("two actual literal declarations",t.literal_declarations,[...c.audit.matchAll(/^(?:theorem|example)\s+literal_[A-Za-z0-9_]+/gm)].length);
  eq("source queries exact names and order",t.source_queries,t.source_commands.map(x=>{const m=x.match(/^#(check|print axioms)\s+(\w+)$/);if(!m)throw new Error("Unexpected source command");return[m[1]==="check"?"check":"axioms","P196.Research.OneEightLow111FourBaseTwoLowerOne."+m[2]];}));
  eq("audit queries exact names and order",t.audit_queries,t.audit_commands.map(x=>{const m=x.match(/^#(check|print axioms)\s+(\w+)$/);if(!m)throw new Error("Unexpected audit command");return[m[1]==="check"?"check":"axioms","P196.Research.OneEightLow111FourBaseTwoLowerOneLiteralAudit."+m[2]];}));
  eq("retained source peer exact source",c.sourcePeer.source,sp);eq("retained source peer exact full audit",c.sourcePeer.full_literal_audit,ap);
  eq("retained full17/17 source and literals",c.sourcePeer.public_interfaces.map(x=>[x.arguments,x.full_literal_arguments]),[[17,17],[17,17]]);
  eq("retained source peer source commands",c.sourcePeer.ordered_commands.source,t.source_commands);
  eq("retained source peer audit commands",c.sourcePeer.ordered_commands.audit,t.audit_commands);
  eq("target source peer Git",t.source_review_blob,"5ecd35d340448ef5833aca45c4986edd2446b8f2");
  eq("actual published source peer data",JSON.parse(c.sourcePeerPublished),c.sourcePeer);
  eq("source peer exact publication",t.source_review_publication,"312c6867bedf18d559db1229ad90482d2cb4c733");
  eq("source peer exact path",t.source_review_path,"research/checkpoints/four-base-two-lower-one-source244/review/INDEPENDENT_SOURCE_REVIEW.json");
  eq("244 native status remains pending",t.source_status,"SOURCE_ONLY_GENUINELY_REVIEWED_NATIVE_PENDING");
  const spans=[
    ["runtime constants","STANDARD_PINS =","\nclass VerificationError"],
    ["strict query parser","def parse_queries(","\nclass Run"],
    ["bounded same-URL HTTP429 transport","    def download(","\n    def native_environment"],
    ["credential-free native environment","    def native_environment(","\n    def stop_group"],
    ["native stages/process accounting","    def stage(","\n    def fetch_source"],
    ["complete ordered three-gate execution","    def execute(","\n    def finalize"],
    ["failure hook and approved public exporter","def emit_leaf_failure_excerpt(","\ndef main()"]
  ];
  const span=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x+a.length);if(x<0||y<0)throw new Error("Missing span "+a);return s.slice(x,y);};
  for(const [name,a,b] of spans)eq("unchanged protected span: "+name,span(c.runner,a,b),span(c.baselineRunner,a,b));
  const counts=[
    ["historical54", 'require(len(recorded) == 54 and len({row["module"] for row in recorded}) == 54,'],
    ["selected38",'require(len(SELECTED_PROVIDERS) == 38 and len(set(SELECTED_PROVIDERS)) == 38 and'],
    ["carriers38",'require(len(carriers) == 38 and len({row["module"] for row in carriers}) == 38 and'],
    ["restored38",'require(len(self.provider_paths) == 38, "Selected accepted providers did not all restore")'],
    ["finalized38",'len(self.report["restored_accepted_objects"]) == 38)'],
    ["authority38",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 38,']
  ];for(const[n,needle]of counts)eq("live count join "+n,count(c.runner,needle),1);
  eq("single accepted leaf final return",count(c.runner,"return len(admitted) == 1"),1);
  eq("single target activation bound",count(c.runner,'activation["maximum_new_targets"] == 1'),1);
  add("exact797 actor guard retained",c.runner.includes('task["agentNumber"] == 797'));
  add("nonempty actual taskID guard retained",c.runner.includes('task.get("taskId")')&&c.runner.includes('.strip()'));
  add("all limits retained",c.runner.includes('"cpu_seconds": 600')&&c.runner.includes('"wall_seconds": 600')&&c.runner.includes('"memory_bytes": 8 * 1024**3')&&c.runner.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&c.runner.includes("FINAL_RESERVE_NS = 30 * 10**9"));
  add("operative current peer alias mandatory",c.workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&c.workflow.includes('fetch(packet+"/"+filename'));
  eq("workflow exact runner SHA occurrences",count(c.workflow,H.fingerprint(c.runner).sha256),2);
  add("workflow current54 identity file",c.workflow.includes("ACCEPTED_OBJECT_IDENTITIES_54.json"));
  add("workflow exact54 identity SHA and bytes",c.workflow.includes(H.fingerprint(c.identityText).sha256)&&c.workflow.includes("len(custody)==57970"));
  const m=c.manifest,id=c.identity,cl=c.closure,oldm=c.oldManifest,oldid=c.oldIdentity,oldcl=c.oldClosure;
  eq("accepted carrier schema matches unchanged engine",m.schema,"p196-closed-accepted-object-carriers-v1");eq("closure complete with no unresolved", [m.complete,m.unresolved],[true,[]]);
  eq("closed sole target order",m.target_order,[t.module]);eq("manifest physical identity SHA",m.physical_custody_sha256,H.fingerprint(c.identityText).sha256);
  eq("original37 complete carrier rows unchanged",m.objects.slice(0,37),oldm.objects);
  eq("original53 complete identity rows unchanged",id.objects.slice(0,53),oldid.objects);
  eq("actual38 carriers",m.objects.length,38);eq("actual54 history",id.objects.length,54);
  eq("carrier order equals source-derived selection",m.objects.map(x=>x.module),selected);
  eq("closure topological order equals selection",cl.topological_order,selected);
  eq("manifest provider-only graph",m.accepted_imports,cl.accepted_imports);
  eq("all original37 graph edges unchanged",Object.fromEntries(oldSelected.map(x=>[x,cl.accepted_imports[x]])),oldcl.accepted_imports);
  eq("sole new provider direct import",cl.accepted_imports.OneEightLow111FourLowerFiniteExit,["OneEightLow111FourMiddleSuccessor"]);
  eq("current target direct imports",cl.direct_imports,t.source_imports);
  const seen=new Set(),active=new Set(),outside=new Set();let cycle=false,missing=false;
  function visit(x){if(x==="Std"){outside.add(x);return;}if(active.has(x)){cycle=true;return;}if(seen.has(x))return;if(!Object.prototype.hasOwnProperty.call(cl.accepted_imports,x)){missing=true;return;}active.add(x);for(const dep of cl.accepted_imports[x])visit(dep);active.delete(x);seen.add(x);}
  for(const x of t.source_imports)visit(x);
  eq("independent reachable provider union", [...seen].sort(),[...selected].sort());add("provider graph is closed and acyclic",!cycle&&!missing);eq("sole external runtime import", [...outside],["Std"]);
  add("every provider follows its accepted imports",selected.every((x,i)=>cl.accepted_imports[x].every(y=>y==="Std"||selected.indexOf(y)<i)));
  eq("provider graph node count",Object.keys(cl.accepted_imports).length,38);
  const actualParts=m.objects.reduce((n,x)=>n+x.parts.length,0);
  const byId=Object.fromEntries(id.objects.map(x=>[x.module,x]));
  const actualBytes=selected.reduce((n,x)=>n+byId[x].bytes,0);
  eq("actual encoded carrier parts",actualParts,94);eq("actual selected decoded bytes",actualBytes,90095816);
  eq("closure reports exact live counts",[cl.selected_total,cl.historical_identity_count,cl.encoded_parts,cl.total_object_bytes],[38,54,94,90095816]);
  const added=m.objects.at(-1),identity=id.objects.at(-1),a=c.admission,tr=c.transport,sup=cl.actual_added_supplier;
  eq("actual242 admission status",a.component_status,"ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
  eq("actual242 module",a.module,"OneEightLow111FourLowerFiniteExit");
  eq("actual242 native tuple",[a.native.run_id,a.native.job_id,a.native.head],[52640259649,162900028553,"8bb647875222192bee93b5f014a35f2a23f4906a"]);
  eq("actual242 reviewed source",a.exact_source,"c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6");
  eq("actual242 full audit",a.exact_audit,"9863d0448f8d9a08f93f9981ccc2a5afb8ff3365");
  const obj=({bytes,sha256,git_blob_sha1,permissions})=>({bytes,sha256,git_blob_sha1,permissions});
  eq("new history identity exact original242 object",obj(identity),a.actual_generated_object);
  eq("new carrier expected exact original242 object",obj(added.expected_object),a.actual_generated_object);
  eq("transport decoded original object",tr.original_object,a.actual_generated_object);
  eq("closure supplier object",sup.object,a.actual_generated_object);
  eq("actual242 base64 encoding",added.encoding,"base64");
  eq("actual242 all12 ordered parts",added.parts,tr.parts.map(p=>({...p,commit:"52df241d63ce33fb95f62957259482cedb9e279c"})));
  eq("actual242 part count",added.parts.length,12);
  eq("actual242 ordered indexes",added.parts.map(p=>p.order),Array.from({length:12},(_,i)=>i+1));
  add("new part paths remain within actual admission root",added.parts.every(p=>p.path.startsWith("research/checkpoints/four-lower-finite-exit-native242repair01-admitted/objects_encoded/")&&!p.path.split("/").includes("..")));
  for(const k of ["bytes","sha256","git_blob_sha1"]){
    eq("actual admission pin "+k,added.admission[k],H.fingerprint(c.admissionText)[k]);
    eq("actual transport pin "+k,added.provenance.transport[k],H.fingerprint(c.transportText)[k]);
    eq("opaque raw public receipt pin "+k,added.admission.actual_receipt[k],H.fingerprint(c.receiptText)[k]);
  }
  eq("new history has no fresh local existence claim",[identity.exists,identity.resolved_path,identity.baseline_path],[null,null,null]);
  eq("actual supplier closed whole charge",sup.whole_wrapper_seconds,"71.892851339");
  eq("actual supplier separate current lower observation",sup.Root_closed_lower,"10565.3262631589926");
  const failed=rows.filter(x=>!x.pass);
  return{schema:"p196-native244-independent-early-controls-v1",status:failed.length?"CURRENT_FINDINGS":"PASS_CURRENT_EARLY_REMAINING_METADATA_PENDING",comparisons:rows.length,passed:rows.length-failed.length,failed:failed.length,rows,qualification:"Current immutable DATA-only executable, target and donor joins. Prior459/16 controls and189/21 source suite are not rerun. The executed baseline is original failed242, with separately actually admitted repaired242 supplier. No provider bytes fetched or decoded; raw public receipt stays opaque. Final metadata and custody remain pending.",no_native_execution:true,no_provider_execution:true,no_old_suite_execution:true};
}