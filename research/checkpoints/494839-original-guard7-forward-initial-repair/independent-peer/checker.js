function verifyForwardInitialRepair(C,H){
const checks=[],ck=(label,ok)=>checks.push({label,pass:!!ok});
function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
for(const[k,x]of Object.entries(C.raw_inputs))ck("whole identity "+k,eq(H.textPin(x.raw),x.pin));
const I=C.inverse,B=I.before.source_text,A=C.current.subject.source_text,old=C.previous,current=C.current;
ck("exact original inverse source",eq(H.textPin(B),I.before.source)&&B===old.subject.source_text);
ck("exact successor inverse source",eq(H.textPin(A),I.after.source)&&A===I.after.source_text);
ck("one forward and reverse",I.forward.length===1&&I.reverse.length===1);
let f=B;for(const[o,i]of I.forward.map((o,i)=>[o,i])){ck("forward region "+i,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}ck("whole forward",f===A);
let r=A;for(const[o,i]of I.reverse.map((o,i)=>[o,i])){ck("reverse region "+i,r.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);r=r.slice(0,o.offset_utf16)+o.after+r.slice(o.offset_utf16+o.before.length);}ck("whole reverse",r===B);
ck("sole measured lines",I.forward[0].before==='    simpa only [initial, hz, if_false] using (rfl : (1 : Int) = Int.ofNat 1)'&&I.forward[0].after==='    change (if b = 0 then (-1 : Int) else 1) = (1 : Int)\n    exact if_neg hz');
ck("24 declarations",current.own_declarations.length===old.own_declarations.length&&current.own_declarations.length===24);
let changed=[];for(let i=0;i<24;i++){const a=current.own_declarations[i],b=old.own_declarations[i];
ck("header "+a.qualified_name,a.full_header===b.full_header&&eq(a.header_identity,b.header_identity));
ck("header bytes "+a.qualified_name,eq(H.textPin(a.full_header),a.header_identity));
ck("whole source region "+a.qualified_name,A.slice(a.source_start_utf16,a.source_end_utf16)===a.full_declaration);
ck("declaration identity "+a.qualified_name,eq(H.textPin(a.full_declaration),a.declaration_identity));
ck("current source "+a.qualified_name,eq(a.source,current.subject.source));
if(a.full_declaration!==b.full_declaration)changed.push(a.name);else ck("literal unchanged "+a.qualified_name,a.full_declaration===b.full_declaration);
}
ck("bounded_initial only",eq(changed,["bounded_initial"]));
const b=current.own_declarations.find(x=>x.name==="bounded_initial");
ck("caller unchanged",b.full_header==='theorem bounded_initial (b : Nat) (hb : b ≤ 1) :\n    BoundedState (initial b)');
ck("same nonzero premise",b.full_declaration.includes("by_cases hz : b = 0")&&b.full_declaration.includes("exact if_neg hz"));
const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),options=s=>[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
ck("imports literal",eq(imports(B),imports(A))&&eq(imports(A),current.subject.imports));
ck("options literal",eq(options(B),options(A))&&eq(options(A),current.subject.options));
ck("10 audits literal",audits(A).length===10&&eq(audits(A),audits(B)));
ck("unchanged driver whole",eq(current.unchanged_type_driver,old.unchanged_type_driver));
ck("driver hash",eq(H.textPin(current.unchanged_type_driver.raw),current.unchanged_type_driver.pin));
ck("24 imported examples",(current.unchanged_type_driver.raw.match(/^example\s*:/gm)||[]).length===24);
for(let i=0;i<10;i++){const a=current.subject.audits[i],p=old.subject.audits[i];ck("ordered audit "+i,a.command===p.command&&a.expected_stdout_name===p.expected_stdout_name&&a.name===p.name&&eq(a.source,current.subject.source));}
for(const d of current.own_declarations)ck("driver exact declaration "+d.qualified_name,current.unchanged_type_driver.raw.includes("@"+d.qualified_name));
ck("provider catalogue literal",eq(current.whole_provider_sources,old.whole_provider_sources));
ck("five direct contracts literal",current.direct_defining_contracts.length===5&&eq(current.direct_defining_contracts,old.direct_defining_contracts));
for(const p of current.whole_provider_sources)ck("provider whole source "+p.module,eq(H.textPin(p.source_text),p.source));
const initial=current.direct_defining_contracts.find(x=>x.name==="initial");ck("literal original initial",initial.full_declaration==='def initial (h : Nat) : State :=\n  ⟨h, 0, h, if h = 0 then -1 else 1, false⟩');
const owner=current.whole_provider_sources.find(x=>x.module===initial.module);ck("initial in exact supplier",owner.source_text.includes(initial.full_declaration));
ck("graph edges literal",eq(current.graph.edges,old.graph.edges));
for(let i=0;i<current.graph.nodes.length;i++){const n=current.graph.nodes[i],p=old.graph.nodes[i];ck("graph "+n.module,n.module===current.subject.module?eq(n.source,current.subject.source)&&n.object===null:eq(n,p));}
const out=C.raw_inputs.diagnostic.raw;
ck("actual error line",out.includes("Recognizer.lean:85:4: error: type mismatch")&&out.includes("True : Prop")&&out.includes("1 = Int.ofNat 1 : Prop"));
const names=[...out.matchAll(/^'([^']+)' depends on axioms:/gm)].map(x=>x[1]);
ck("exact original output order",eq(names,current.subject.audits.map(x=>x.expected_stdout_name)));
ck("original sorryAx rejection retained",out.includes("sorryAx")&&current.original_guard7.source_status==="REJECTED"&&current.original_guard7.qualified_object===null);
ck("no sorry/admit/axiom/native_decide in new source",!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(A));
ck("pending fresh compilation",current.status==="SOURCE_ONLY_MEASURED_SUCCESSOR_COMPILATION_PENDING"&&current.source_execution===0&&current.provider_execution===0);
ck("whole API inverse",C.api_inverse.before_raw===C.raw_inputs.previous_api.raw&&C.api_inverse.after_raw===C.raw_inputs.current_api.raw);
const inv=JSON.parse(C.custody.inventory.raw),batch=JSON.parse(C.custody.batch.raw);
ck("original run/join",inv.original_run===52955102042&&inv.original_job===163954007275&&batch.run_id===52955102042);
for(const [path,v] of Object.entries(C.original_members)){const row=inv.files.find(x=>x.path===path);ck("custody member "+path,!!row&&eq(H.textPin(v.raw),{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256}));}
const receipt=JSON.parse(C.original_members["source_0/RECEIPT.json"].raw),qualified=JSON.parse(C.original_members["source_0/QUALIFIED_RECEIPT.json"].raw),consumed=JSON.parse(C.original_members["source_0/SOURCE_CONSUMED.json"].raw),started=JSON.parse(C.original_members["source_0/PROCESS_STARTED.json"].raw);
ck("exact batch receipt",eq(batch.results[0],qualified)&&eq(receipt,qualified.original)&&eq(receipt,current.original_guard7.original_receipt_from_batch));
ck("actual rejected no object",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.adoptable_object===false&&qualified.usable_fresh_object===false);
ck("original consumed only once",consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&eq(consumed.target.source,I.before.source)&&receipt.original_invocations===1&&started.new_guard_source_compiler_invocations===1);
ck("same source and limits",eq(receipt.source,I.before.source)&&eq(started.source,I.before.source)&&eq(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
for(const key of ["stdout","stderr"]){const pin=H.textPin(C.original_members["source_0/"+key.toUpperCase()+".txt"].raw);ck("original stream receipt "+key,pin.bytes===receipt[key].bytes&&pin.sha256===receipt[key].sha256);}
ck("original exact audit list",eq(consumed.target.audits,current.subject.audits.map(x=>x.expected_stdout_name)));
const failures=checks.filter(x=>!x.pass);return{schema:"P196_GUARD7_FORWARD_INITIAL_REPAIR_INDEPENDENT_CHECKS_V1",status:failures.length?"FINDINGS":"PASS_STATIC_ONLY",checks,counts:{comparisons:checks.length,findings:failures.length,headers:24,unchanged_declarations:23,audits:10,imported_types:24},failures,source_execution:false,provider_execution:false,qualification:"Independent text and exact-data comparison of Root's one-site repair. Prior runtime_setup authorship and Frontier's predecessor review remain explicit; no compiler or provider is invoked."};
}