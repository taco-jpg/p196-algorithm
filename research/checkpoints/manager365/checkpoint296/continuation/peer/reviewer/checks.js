// Independent pure-JavaScript source/data checks. No target Python or Lean execution.
function checkData(I,H){
 const C=[],A=(name,pass)=>C.push({name,pass:!!pass}),J=JSON.parse,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const o=J(I.originalInput),n=J(I.input),c=n.continuation,p=J(I.execution),r=J(I.recovery);
 for(const k of ["graph","graph_artifact","providers","provider_transport_artifact","runtime","stdlib","stdlib_manifest_identity","source_peer_references","source_peer_records","accepted_provider_admission_records","preserved_history","failure_policy"])A(k+":unchanged",eq(n[k],o[k]));
 A("20_input_files",n.files.length===20);
 const old=new Map(o.files.map(f=>[f.path,f])),files=new Map(n.files.map(f=>[f.path,f]));
 for(const f of n.files){A(f.path+":hash",eq(H.ident(f.body),f.identity));if(![n.targets[2].audit_path,n.targets[3].audit_path].includes(f.path))A(f.path+":literal",eq(f,old.get(f.path)));}
 for(let i=0;i<5;i++){
  const t=n.targets[i],q=o.targets[i];
  for(const k of ["module","source","source_imports","audit_path","audit_imports","full_examples","explicit_arguments","queries","source_options","scope","peer"])A(t.module+":"+k,eq(t[k],q[k]));
  const body=files.get(t.audit_path).body;
  A(t.module+":full_examples",(body.match(/^example\b/gm)||[]).length===t.full_examples);
  A(t.module+":all_queries",eq([...body.matchAll(/^#print\s+axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.queries.map(q=>q.name)));
 }
 A("third_overlay_exact",files.get(n.targets[2].audit_path).body===I.audit3);
 A("fourth_overlay_exact",files.get(n.targets[3].audit_path).body===I.audit4);
 A("fifth_audit_unchanged",eq(n.targets[4].audit,o.targets[4].audit));
 A("driver_selected_pin",eq(H.ident(I.driver),n.driver_identity));
 A("10_providers_1471stdlib5runtime",n.providers.length===10&&n.stdlib.files.length===1471&&n.runtime.files.length===5);
 const nodes=new Map(n.graph.nodes.map(x=>[x.module,x])),seen=new Set(),active=new Set(),edges=[],outside=[];
 function walk(x){if(seen.has(x))return;if(active.has(x))throw Error("cycle");active.add(x);for(const y of nodes.get(x).imports){if(y.startsWith("P196.")){edges.push({from:x,to:y});walk(y);}else outside.push({from:x,to:y});}active.delete(x);seen.add(x);}
 n.targets.forEach(t=>walk(t.module));const sort=a=>a.slice().sort((x,y)=>(x.from+x.to).localeCompare(y.from+y.to));
 A("minimal15_16_2",seen.size===15&&edges.length===16&&outside.length===2&&outside.every(e=>e.to==="Std"));A("exact_edges",eq(sort(edges),sort(n.graph.edges)));
 const orig=new Map(r.members.map(m=>[m.path,m]));A("19_original_members",c.selected_members.length===19);
 for(const m of c.selected_members){const x=orig.get(m.path);A(m.relative+":original_crc_identity",!!x&&eq(x.identity,m.identity)&&x.zip_crc32===m.zip_crc32&&m.path==="52888368899-attempt1/"+m.relative);}
 for(const [key,text]of [["original_execution",I.execution],["original_outer_result",I.outerReceipt],["original_journal",I.journal],["original_binding",I.originalBinding],["original_recovery",I.recovery],["prefix_local_admission",I.admission]])A(key+":direct_read",eq(c[key],H.ident(text)));
 A("admission_body_exact",c.prefix_admission_record.body===I.admission);
 A("original_failure_actual",p.failure.message==="03-full-audit_PROCESS_FAILURE"&&p.status==="FAILED_OR_BLOCKED"&&p.stages.length===9&&p.targets.length===3);
 let inherited=0;const adm=J(I.admission);
 for(let i=0;i<3;i++){
  const t=n.targets[i],b=c.original_objects[i],v=p.targets[i],selected=c.selected_members.find(m=>m.relative===b.relative);
  A(t.module+":same_source_object",b.module===t.module&&b.order===i+1&&eq(b.source,t.source)&&eq(v.source,t.source)&&eq(v.object_after_strict,b.object)&&!!selected&&eq(selected.identity,b.object));
  A(t.module+":prior_audit",eq(b.audit,v.audit)&&eq(b.audit,i===2?c.audit_repair.before:t.audit));
  const ss=p.stages.slice(i*3,i*3+3);A(t.module+":stage_order",eq(ss.map(s=>s.kind),["01-strict","02-official-replay","03-full-audit"]));
  ss.forEach((s,j)=>{const failed=i===2&&j===2;A(t.module+":"+s.kind+":status",s.module===t.module&&s.returncode===(failed?1:0)&&s.status===(failed?"PROCESS_FAILURE":"EXIT_ZERO")&&s.all_inputs_unchanged===true&&eq(s.inputs_before,s.inputs_after));const l=c.selected_members.find(m=>m.relative==="capture/logs/"+t.module+"/"+s.kind+".log");A(t.module+":"+s.kind+":log",!!l&&eq(l.identity,s.log_identity));if(!failed)inherited++;if(j===1)A(t.module+":replay_marker",s.target_replayed===true);});
  if(i<2)A(t.module+":admission",eq(adm.targets[i].source,t.source)&&eq(adm.targets[i].object,b.object)&&eq(adm.targets[i].audit,t.audit)&&eq(v.object_after_all_gates,b.object));
 }
 A("eight_historical_gates",inherited===8&&c.reused_proof_stages===8);
 const plan=n.targets.slice(2).map((t,i)=>({module:t.module,mode:i===0?"CORRECTED_FULL_AUDIT_ONLY":"UNENTERED_ALL_THREE",stages:i===0?["03-full-audit"]:["01-strict","02-official-replay","03-full-audit"]}));
 A("seven_only_new_gates",eq(plan,c.continuation_plan)&&c.new_proof_stages===7);
 A("original600_cap_and_debit",c.cap_seconds===600&&c.prior_seconds===71.851875443&&c.remaining_seconds===528.148124557&&c.prior_seconds+c.remaining_seconds===600);
 const terminal=I.journal.trim().split("\n").map(J).filter(x=>x.kind==="OUTER_TERMINAL");
 A("exact_original_terminal",terminal.length===1&&terminal[0].elapsed_seconds===c.prior_terminal_elapsed_raw&&Math.abs(c.prior_seconds-terminal[0].elapsed_seconds)<1e-9);
 return C;
}

function checkInverse(I,H) {
 const out=[]; const ck=(name,pass)=>out.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const inv=JSON.parse(I.inverse);
 const pairs={"execute_serial.py":[I.originalDriver,I.driver],"outer.py":[I.originalOuter,I.outer],"disabled-workflow.yml":[I.originalWorkflow,I.workflow]};
 for(const p of inv.source_text_patches){
  const [a,b]=pairs[p.path]; ck(p.path+":before_pin",eq(H.ident(a),p.before)); ck(p.path+":after_pin",eq(H.ident(b),p.after));
  let s=a;
  for(let n=0;n<p.spans.length;n++){const x=p.spans[n];ck(p.path+":forward_span_"+n,s.slice(x.staged_offset,x.staged_offset+x.before.length)===x.before);s=s.slice(0,x.staged_offset)+x.after+s.slice(x.staged_offset+x.before.length);}
  ck(p.path+":whole_forward",s===b);
  for(let n=p.spans.length-1;n>=0;n--){const x=p.spans[n];ck(p.path+":inverse_span_"+n,s.slice(x.staged_offset,x.staged_offset+x.after.length)===x.after);s=s.slice(0,x.staged_offset)+x.before+s.slice(x.staged_offset+x.after.length);}
  ck(p.path+":whole_inverse",s===a);
 }
 const p=inv.input_json_patch;
 ck("input:before_pin",eq(H.ident(I.originalInput),p.before));ck("input:after_pin",eq(H.ident(I.input),p.after));
 const at=(obj,path)=>{for(const k of path)obj=obj[k];return obj;};
 let obj=JSON.parse(I.originalInput);
 for(let n=0;n<p.operations.length;n++){
  const x=p.operations[n],q=at(obj,x.path.slice(0,-1)),k=x.path.at(-1);
  ck("input:forward_op_"+n,Object.prototype.hasOwnProperty.call(q,k)===x.before_exists&&(!x.before_exists||eq(q[k],x.before)));
  if(x.after_exists)q[k]=x.after;else delete q[k];
 }
 ck("input:whole_forward",JSON.stringify(obj,null,2)+"\n"===I.input);
 for(let n=p.operations.length-1;n>=0;n--){
  const x=p.operations[n],q=at(obj,x.path.slice(0,-1)),k=x.path.at(-1);
  ck("input:inverse_op_"+n,Object.prototype.hasOwnProperty.call(q,k)===x.after_exists&&(!x.after_exists||eq(q[k],x.after)));
  if(x.before_exists)q[k]=x.before;else delete q[k];
 }
 ck("input:whole_inverse",JSON.stringify(obj,null,2)+"\n"===I.originalInput);
 return out;
}

function checkBindings(I,H) {
 const out=[]; const ck=(name,pass)=>out.push({name,pass:!!pass}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const B=JSON.parse(I.input),T=JSON.parse(I.triggerTemplate),O=JSON.parse(I.bindingTemplate),R=JSON.parse(I.enableRecipe);
 const lit=(name)=>JSON.parse(I.outer.match(new RegExp("^"+name+" = json\\.loads\\(r'''([^\\n]+)'''\\)","m"))[1]);
 const pin=lit("PIN"),prior=lit("PRIOR_BINDING"),bound=lit("ORIGINAL_BOUND"),mods=lit("MODULES");
 ck("outer:driver_pin",eq(pin.driver,H.ident(I.driver)));ck("outer:input_pin",eq(pin.input,H.ident(I.input)));
 ck("outer:original_binding_whole",eq(bound,JSON.parse(I.originalBinding)));
 ck("outer:target_order",eq(mods,B.targets.map(x=>x.module)));
 for(const [n,body] of [["original_execution",I.execution],["original_outer_result",I.outerReceipt],["original_binding",I.originalBinding],["original_journal",I.journal],["original_recovery",I.recovery]])ck("prior:"+n,eq(prior[n],H.ident(body)));
 ck("prior:fixed_cap",prior.original_cap_seconds===600&&prior.prior_seconds===71.851875443&&prior.remaining_seconds===528.148124557&&prior.prior_seconds+prior.remaining_seconds===600);
 ck("prior:only_seven",prior.first_three_source_compile===0&&prior.first_three_replay===0&&prior.new_proof_stages===7);
 const frozen={driver:H.ident(I.driver),input:H.ident(I.input),restorer:pin.restorer,outer:H.ident(I.outer)};
 for(const [n,x] of [["binding",O],["trigger",T]]){ck(n+":exact_prior",eq(x.prior,prior));ck(n+":exact_frozen",eq(x.frozen,frozen));ck(n+":disabled",x.status.startsWith("DISABLED"));ck(n+":original_attempt",x.original_attempt===1&&x.continuation_attempt===1);}
 ck("binding:no_run_claim",O.run_id===null&&O.expected_head_sha===null&&O.workflow_id===null&&O.nonce===null);
 ck("binding:no_authority_reuse",["frozen61_authority","frozen_exact173_authority","consumed949_f13_authority","native24_authority","automatic_retry","provider_proof"].every(k=>O[k]===false));
 ck("binding:old_history",eq(O.owner_task_ledger.attempt_history[0],bound.owner_task_ledger.attempt_history[0]));
 ck("binding:remaining_accounting",O.owner_task_ledger.native_attempts_before===1&&O.owner_task_ledger.continuation_attempts_before===0&&O.owner_task_ledger.charged_seconds_before===71.851875443&&O.owner_task_ledger.remaining_seconds_before===528.148124557);
 ck("trigger:no_active_parent",T.parent_commit===null&&T.nonce===null);
 const raw64=I.workflow.match(/raw = base64\.b64decode\("([A-Za-z0-9+/=]+)", validate=True\)/)[1];
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", vals=new Map([...abc].map((v,i)=>[v,i]));
 const bytes=[];let acc=0,bits=0;for(const c of raw64){if(c==="=")break;acc=(acc<<6)|vals.get(c);bits+=6;if(bits>=8){bits-=8;bytes.push((acc>>bits)&255);}}
 ck("workflow:decoded_outer",eq(H.identBytes(bytes),H.ident(I.outer)));
 ck("workflow:outer_length",I.workflow.includes("assert len(raw) == "+H.ident(I.outer).bytes));
 ck("workflow:outer_sha256",I.workflow.includes('== "'+H.ident(I.outer).sha256+'"'));
 ck("workflow:outer_git",I.workflow.includes('== "'+H.ident(I.outer).git_blob+'"'));
 ck("workflow:clock_before_decode",I.workflow.indexOf("P196_CAPTURED_START = time.monotonic()")<I.workflow.indexOf("raw = base64."));
 ck("workflow:disabled_gates",I.workflow.includes("if: ${{ false }}")&&I.workflow.includes('P196_OUTER_ENABLED: "DISABLED"'));
 ck("workflow:new_trigger_only",I.workflow.includes("growing_return_native/CONTINUATION_ACTIVATION.json")&&!I.workflow.includes("growing_return_native/ACTIVATION.json"));
 ck("workflow:read_only",I.workflow.includes("contents: read")&&I.workflow.includes("actions: read")&&I.workflow.includes("issues: read")&&!I.workflow.includes(": write"));
 ck("workflow:fixed_upload",I.workflow.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("workflow:original_capture",I.workflow.includes("/*/original/"));
 let w=I.workflow;
 ck("enable:disabled_identity",eq(H.ident(w),R.disabled_workflow));
 for(let i=0;i<R.exact_spans.length;i++){const s=R.exact_spans[i];ck("enable:span_"+i,w.slice(s.staged_offset,s.staged_offset+s.before.length)===s.before);w=w.slice(0,s.staged_offset)+s.after+w.slice(s.staged_offset+s.before.length);}
 ck("enable:exact_three_spans",R.exact_spans.length===3);
 ck("enable:computed_identity",eq(H.ident(w),R.computed_enabled_workflow));
 ck("enable:templates_match_computed",eq(T.workflow_identity,R.computed_enabled_workflow)&&eq(O.workflow_identity,R.computed_enabled_workflow));
 for(let i=R.exact_spans.length-1;i>=0;i--){const s=R.exact_spans[i];ck("enable:inverse_span_"+i,w.slice(s.staged_offset,s.staged_offset+s.after.length)===s.after);w=w.slice(0,s.staged_offset)+s.before+w.slice(s.staged_offset+s.after.length);}
 ck("enable:inverse_whole",w===I.workflow);
 return out;
}

// Inputs are exact immutable bodies listed in INPUT_REFERENCES.json.
// H is the separately pinned byte-identity helper.

function checkCustody(C,H){const out=[];for(const m of C.members)out.push({name:"author_member:"+m.path,pass:JSON.stringify(H.ident(m.body))===JSON.stringify(m.identity)});const b=JSON.parse(C.members.find(m=>m.path==="controller/INPUT_BUNDLE.json").body);for(const m of b.files)out.push({name:"nested_lean:"+m.path,pass:JSON.stringify(H.ident(m.body))===JSON.stringify(m.identity)});return out;}

function runReview(I, authorComplete, H) {
  return { data: checkData(I,H), inverse: checkInverse(I,H), bindings: checkBindings(I,H), custody: checkCustody(authorComplete,H) };
}
