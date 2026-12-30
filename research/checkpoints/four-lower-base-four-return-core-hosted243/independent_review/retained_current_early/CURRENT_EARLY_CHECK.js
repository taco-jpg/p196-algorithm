function readPythonJsonConstant(text,name) {
  const line=text.split("\n").find(x=>x.startsWith(name+" = "));
  if(!line)throw Error("missing constant "+name);
  const raw=line.slice(name.length+3);let out="",quote=false,escaped=false;
  for(let i=0;i<raw.length;){
    const ch=raw[i];
    if(quote){out+=ch;i++;if(escaped){escaped=false;continue;}if(ch==="\\"){escaped=true;continue;}if(ch==='"')quote=false;continue;}
    if(ch==='"'){quote=true;out+=ch;i++;continue;}
    if(/[A-Za-z_]/.test(ch)){const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(raw.slice(i));const t=m[0];const translated={None:"null",True:"true",False:"false"};if(!Object.hasOwn(translated,t))throw Error("non-Python-JSON bare token "+t);out+=translated[t];i+=t.length;continue;}
    out+=ch;i++;
  }
  if(quote||escaped)throw Error("unterminated constant");
  return JSON.parse(out);
}

function review243EarlyCurrent(c,H){
 const rows=[],same=(a,b)=>H.canon(a)===H.canon(b);
 const add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(name,a,b)=>add(name,same(a,b),same(a,b)?undefined:{actual:typeof a==="string"?H.fingerprint(a):a,expected:typeof b==="string"?H.fingerprint(b):b});
 const count=(s,t)=>s.split(t).length-1;
 const d=JSON.parse(c.delta),m=JSON.parse(c.manifest),ids=JSON.parse(c.identities),cl=JSON.parse(c.closure);
 const bm=JSON.parse(c.baselineManifest),bi=JSON.parse(c.baselineIdentities),sp=JSON.parse(c.sourcePeer),a=JSON.parse(c.admission),tr=JSON.parse(c.transport);
 eq("current15 runner groups",d.runner_groups.length,15);eq("current10 workflow groups",d.workflow_groups.length,10);
 for(const [label,base,current,groups] of [["runner",c.baselineRunner,c.runner,d.runner_groups],["workflow",c.baselineWorkflow,c.workflow,d.workflow_groups]]){
   let out=base;
   for(let i=0;i<groups.length;i++){const g=groups[i],n=g.occurrences??1;eq(label+" forward anchor "+(i+1),count(out,g.before),n);out=out.split(g.before).join(g.after);}
   eq(label+" complete forward",out,current);out=current;
   for(let i=groups.length-1;i>=0;i--){const g=groups[i],n=g.occurrences??1;eq(label+" inverse anchor "+(i+1),count(out,g.after),n);out=out.split(g.after).join(g.before);}
   eq(label+" complete inverse",out,base);
 }
 for(const [key,body,pin] of [["runner",c.runner,d.current_runner],["workflow",c.workflow,d.current_workflow],["baseline runner",c.baselineRunner,d.baseline_runner],["baseline workflow",c.baselineWorkflow,d.baseline_workflow]])eq(key+" full byte identity",H.fingerprint(body),pin);
 eq("actual source-failed baseline head",d.baseline_head,"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7");
 const ts=readPythonJsonConstant(c.runner,"TARGETS"),selected=readPythonJsonConstant(c.runner,"SELECTED_PROVIDERS"),oldSelected=readPythonJsonConstant(c.baselineRunner,"SELECTED_PROVIDERS"),t=ts[0];
 eq("sole243 target",ts.map(x=>x.module),["OneEightLow111FourLowerBaseFourReturn"]);
 eq("exact new provider selection",selected,[...oldSelected,"OneEightLow111FourLowerFiniteExit"]);
 eq("selected unique38",new Set(selected).size,38);add("new target not restored as accepted",!selected.includes(t.module));
 const s=H.fingerprint(c.source),au=H.fingerprint(c.audit);
 eq("source bytes and SHA",t.source_pin,[s.bytes,s.sha256]);eq("source Git",t.source_git_sha1,s.git_blob_sha1);
 eq("full audit bytes and SHA",t.audit_pin,[au.bytes,au.sha256]);eq("full audit Git",t.audit_git_sha1,au.git_blob_sha1);
 const imports=text=>[...text.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 const commands=text=>text.split("\n").filter(x=>x.startsWith("#"));
 const namespace=text=>{const x=[...text.matchAll(/^namespace\s+([A-Za-z0-9_.]+)\s*$/gm)];if(x.length!==1)throw Error("namespace count");return x[0][1];};
 const queries=(text,ns)=>commands(text).map(x=>{const m=/^#(check|print axioms) (\w+)$/.exec(x);if(!m)throw Error("unexpected query "+x);return[m[1]==="check"?"check":"axioms",ns+"."+m[2]];});
 eq("source direct imported supplier",imports(c.source),["OneEightLow111FourLowerFiniteExit"]);eq("runner source import list",t.source_imports,imports(c.source));
 eq("full audit sole target import",t.audit_imports,imports(c.audit));eq("audit actual module import",imports(c.audit),[t.module]);
 eq("source six ordered commands",t.source_commands,commands(c.source));eq("audit six ordered commands",t.audit_commands,commands(c.audit));
 eq("six plus six command counts",[commands(c.source).length,commands(c.audit).length],[6,6]);
 eq("source actual namespace query list",t.source_queries,queries(c.source,namespace(c.source)));eq("audit actual namespace query list",t.audit_queries,queries(c.audit,namespace(c.audit)));
 eq("three literal declarations",t.literal_declarations,[...c.audit.matchAll(/^theorem literal_\w+/gm)].length);eq("literal count fixed",t.literal_declarations,3);
 eq("genuine169 source authority",sp.source,s);eq("genuine169 full audit authority",sp.full_audit,au);
 eq("source peer current counts",[sp.current_comparisons.passed,sp.current_comparisons.failed,sp.proof_type_assessments.count],[169,0,20]);
 eq("source peer three retained17 interfaces",sp.public_interfaces.map(x=>[x.arity,x.full_literal_arity]),[[17,17],[17,17],[17,17]]);
 eq("source peer exact Git",t.source_review_blob,H.fingerprint(c.sourcePeer).git_blob_sha1);
 eq("source peer immutable origin",t.source_review_origin,{kind:"immutable_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:H.fingerprint(c.sourcePeer).git_blob_sha1});
 eq("source native remains pending",t.source_status,"SOURCE_ONLY_GENUINELY_REVIEWED_NATIVE_PENDING");
 const spans=[
 ["runtime pins","STANDARD_PINS =","\nclass VerificationError"],
 ["strict query parser","def parse_queries(","\nclass Run"],
 ["bounded download","    def download(","\n    def native_environment"],
 ["native environment","    def native_environment(","\n    def stop_group"],
 ["process stages","    def stage(","\n    def fetch_source"],
 ["three ordered gates","    def execute(","\n    def finalize"],
 ["failure and public evidence helpers","def emit_leaf_failure_excerpt(","\ndef main()"]
 ];
 function span(text,start,end){const i=text.indexOf(start),j=text.indexOf(end,i+start.length);if(i<0||j<0)throw Error("span missing "+start);return text.slice(i,j);}
 for(const [label,start,end] of spans)eq("protected exact "+label,span(c.runner,start,end),span(c.baselineRunner,start,end));
 const gates=[
 ["historical54",'require(len(recorded) == 54 and len({row["module"] for row in recorded}) == 54,'],
 ["selected38",'require(len(SELECTED_PROVIDERS) == 38 and len(set(SELECTED_PROVIDERS)) == 38 and'],
 ["carriers38",'require(len(carriers) == 38 and len({row["module"] for row in carriers}) == 38 and'],
 ["restored38",'require(len(self.provider_paths) == 38, "Selected accepted providers did not all restore")'],
 ["finalized38",'len(self.report["restored_accepted_objects"]) == 38)'],
 ["authority38",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 38,']
 ];
 for(const [label,needle]of gates)eq("live exact count "+label,count(c.runner,needle),1);
 eq("one accepted leaf finalization",count(c.runner,"return len(admitted) == 1"),1);
 eq("one new target activation",count(c.runner,'activation["maximum_new_targets"] == 1'),1);
 add("exact797 actor guard",c.runner.includes('task["agentNumber"] == 797'));
 add("nonempty current task ID",c.runner.includes('task.get("taskId")')&&c.runner.includes('.strip()'));
 add("resource limits retained",['"cpu_seconds": 600','"wall_seconds": 600','"memory_bytes": 8 * 1024**3',"RUNNER_BUDGET_NS = 750 * 10**9","FINAL_RESERVE_NS = 30 * 10**9"].every(x=>c.runner.includes(x)));
 eq("workflow runner SHA joins",count(c.workflow,H.fingerprint(c.runner).sha256),2);
 eq("workflow identity filename joins",count(c.workflow,"ACCEPTED_OBJECT_IDENTITIES_54.json"),2);
 add("workflow current physical byte/hash",c.workflow.includes('len(custody)==58012')&&c.workflow.includes(H.fingerprint(c.identities).sha256));
 add("operative peer alias mandatory",c.workflow.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
 add("workflow strict time limits",c.workflow.includes("timeout-minutes: 14")&&c.workflow.includes("timeout-minutes: 13")&&c.workflow.includes("timeout-minutes: 1"));
 add("workflow minimal permissions and exact branch",c.workflow.includes("permissions: {}")&&c.workflow.includes("p196-custody/f86-v163-recovery"));
 eq("schema matches fixed engine",m.schema,"p196-closed-accepted-object-carriers-v1");eq("closed manifest complete",[m.complete,m.unresolved],[true,[]]);
 eq("manifest target order",[...m.target_order],[t.module]);eq("manifest physical SHA",m.physical_custody_sha256,H.fingerprint(c.identities).sha256);
 eq("all original37 complete carriers retained",m.objects.slice(0,37),bm.objects);
 eq("all original53 complete identities retained",ids.objects.slice(0,53),bi.objects);
 eq("current carriers/history counts",[m.objects.length,ids.objects.length],[38,54]);
 eq("carrier modules equal selection",m.objects.map(x=>x.module),selected);eq("closure topological order",cl.topological_order,selected);
 eq("manifest and closure graphs",m.accepted_imports,cl.accepted_imports);
 eq("all original graph rows retained",Object.fromEntries(oldSelected.map(x=>[x,cl.accepted_imports[x]])),bm.accepted_imports);
 eq("new242 graph import",cl.accepted_imports.OneEightLow111FourLowerFiniteExit,["OneEightLow111FourMiddleSuccessor"]);
 eq("current target direct imports",cl.direct_imports,t.source_imports);
 const seen=new Set(),active=new Set(),outside=new Set();let bad=false;
 function visit(x){if(x==="Std"){outside.add(x);return;}if(active.has(x)){bad=true;return;}if(seen.has(x))return;if(!Object.hasOwn(cl.accepted_imports,x)){bad=true;return;}active.add(x);cl.accepted_imports[x].forEach(visit);active.delete(x);seen.add(x);}
 t.source_imports.forEach(visit);
 eq("independent minimal reachable closure",[...seen].sort(),[...selected].sort());add("closed acyclic graph",!bad);eq("sole runtime external import",[...outside],["Std"]);
 add("topological prerequisite order",selected.every((x,i)=>cl.accepted_imports[x].every(y=>y==="Std"||selected.indexOf(y)<i)));
 const byId=Object.fromEntries(ids.objects.map(x=>[x.module,x])),parts=m.objects.reduce((n,x)=>n+x.parts.length,0),bytes=selected.reduce((n,x)=>n+byId[x].bytes,0);
 eq("actual total carrier parts",parts,94);eq("actual decoded provider bytes",bytes,90095816);
 eq("closure declared counts",[cl.selected_total,cl.historical_identity_count,cl.encoded_parts,cl.total_object_bytes],[38,54,94,90095816]);
 const added=m.objects.at(-1),identity=ids.objects.at(-1),supplier=cl.actual_added_suppliers[0],obj=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,permissions:x.permissions});
 eq("one added supplier",cl.actual_added_suppliers.length,1);
 eq("actual repaired242 status",a.component_status,"ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 eq("actual repaired242 tuple",[a.native.run_id,a.native.job_id,a.native.head],[52640259649,162900028553,"8bb647875222192bee93b5f014a35f2a23f4906a"]);
 eq("actual admitted source/audit",[a.exact_source,a.exact_audit],["c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6","9863d0448f8d9a08f93f9981ccc2a5afb8ff3365"]);
 eq("new identity matches admitted object",obj(identity),a.actual_generated_object);eq("new carrier matches admitted object",obj(added.expected_object),a.actual_generated_object);
 eq("transport object matches admitted object",tr.original_object,a.actual_generated_object);eq("closure supplier object",supplier.object,a.actual_generated_object);
 eq("actual encoding",added.encoding,"base64");eq("all12 ordered immutable parts",added.parts,tr.parts.map(x=>({...x,commit:"52df241d63ce33fb95f62957259482cedb9e279c"})));
 eq("part order",added.parts.map(x=>x.order),Array.from({length:12},(_,i)=>i+1));
 add("bounded actual part paths",added.parts.every(x=>x.path.startsWith("research/checkpoints/four-lower-finite-exit-native242repair01-admitted/objects_encoded/")&&!x.path.split("/").includes("..")));
 for(const key of ["bytes","sha256","git_blob_sha1"]){
   eq("admission exact pin "+key,added.admission[key],H.fingerprint(c.admission)[key]);
   eq("transport exact pin "+key,added.provenance.transport[key],H.fingerprint(c.transport)[key]);
   eq("opaque full receipt exact pin "+key,added.admission.actual_receipt[key],H.fingerprint(c.receipt)[key]);
 }
 eq("no new physical existence claim",[identity.exists,identity.resolved_path,identity.baseline_path],[null,null,null]);
 eq("accepted supplier closed charge",supplier.whole_wrapper_seconds,"71.892851339");
 return {schema:"p196-sole243-independent-current-early-control-review-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_EXECUTABLE_AND_PROVIDER_BINDINGS_FINAL_METADATA_PENDING":"CURRENT_REVIEW_FINDING",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,qualification:"Current243 only. Earlier source169/20 and baseline459/16 are read as authority, not rerun. Final metadata/origin/authority joins remain pending.",native:0,provider:0,old_suite_runs:0};
}
