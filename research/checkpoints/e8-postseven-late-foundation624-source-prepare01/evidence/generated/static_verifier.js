(function verify(F,C,N,D,W,Refs,H,G){
const checks=[];const ck=(name,pass,detail={})=>{checks.push({name,pass:!!pass,detail});};
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)), pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
const order=N.descriptor.value.target_order, foundation=F.admission.value.actual.added_module;
for(const [role,f]of Object.entries(F))ck("complete ordinary input "+role,eq(G.textPin(f.text),f.pin),f.pin);
for(const [id,f]of Object.entries(Refs))ck("complete supplier/helper input "+id,eq(G.textPin(f.text),f.pin)&&f.pin.git_blob===id,f.pin);
ck("fixed selected parent",C.parent==="d9a4c95d2f69ea0bb2f846fa3430ba0f1c22c494"&&C.parent_tree==="26f48dfd20ff0ce36620630e513950ce5e25a5cb");
ck("exact ordered source pair",eq(order,["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"]));
ck("exact source pins",F.postsource.pin.git_blob==="b18db9fe7a60d84ec401377757ac5625a4758b99"&&F.latesource.pin.git_blob==="983f1c5b55cd6fc4ba1a695eba1711f5db886d92");
ck("root source review current",F.pairgenuine.value.status==="PASS_CURRENT_CONTEXT_API_AND_CUSTODY_REUSING_PRIOR_GENUINE_UNCOMPILED"&&F.pairgenuine.value.total_current_checks===1632&&F.pairgenuine.value.failed===0);
for(const key of ["packet","complete_API","dependencies","author_manifest","author_custody","accepted_foundation","accepted_foundation_root"]){
const expected={packet:F.pairpacket.pin,complete_API:F.pairAPI.pin,dependencies:F.pairdeps.pin,author_manifest:F.pairAuthorManifest.pin,author_custody:F.pairAuthorCustody.pin,accepted_foundation:F.foundationrecord.pin,accepted_foundation_root:F.foundationroot.pin}[key];
ck("source review "+key,eq(F.pairgenuine.value[key],expected));}
ck("actual admission distinct forest",F.admission.value.status==="ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_FOUNDATION"&&F.admission.value.verification.failed===0);
ck("actual624 and parent623 counts",Object.keys(F.actualmap.value).length===624&&Object.keys(F.parentmap.value).length===623);
for(const [module,record]of Object.entries(F.parentmap.value))ck("complete parent record preserved "+module,eq(F.actualmap.value[module],record));
ck("sole Foundation addition",eq(Object.keys(F.actualmap.value).filter(m=>!Object.hasOwn(F.parentmap.value,m)),[foundation]));
ck("accepted Foundation identity",eq(F.actualmap.value[foundation],F.admission.value.actual.added_record)&&F.actualmap.value[foundation].source_sha256===F.foundationroot.value.source.sha256&&F.actualmap.value[foundation].object_sha256===F.foundationroot.value.object.sha256);
ck("Foundation input only",!order.includes(foundation)&&F.foundationroot.value.accepted_module_count===1&&F.foundationroot.value.accepted_endpoint_count===1);
ck("failed siblings absent",order.every(m=>!Object.hasOwn(F.actualmap.value,m)));
ck("original failed master retained",F.actualreceipt.value.parent_master_status==="failed"&&F.actualreceipt.value.accepted_target_count===1&&F.actualreceipt.value.reused_existing_pair_count===623);
ck("actual metadata exact",eq(N.accepted,{intake_receipt_sha256:F.actualreceipt.pin.sha256,modules_sha256:F.actualmap.pin.sha256,pairs:624,source_plan_sha256:F.actualplan.pin.sha256}));
ck("uncreated source outputs null",N.descriptor.value.actual_source_freeze===null&&N.descriptor.value.native_result===null&&N.inputcontract.value.actual_new_source_freeze===null);
ck("required102 authority",F.required.value.record_count===102&&eq(F.required.value.actual_map,F.actualmap.pin)&&eq(F.required.value.accepted_root,F.foundationroot.pin));
for(const [module,record]of Object.entries(F.required.value.records))ck("complete required record "+module,eq(record,F.actualmap.value[module]));
for(const [module,record]of Object.entries(F.pairdeps.value.original_required_records))ck("historical101 complete record "+module,eq(record,F.required.value.records[module]));
ck("current df79 validator",F.df79.pin.git_blob==="df79cd16ec1e326832c9e4a311bfd2c4f0b54cce"&&F.actualplan.value.intake_sha256===F.df79.pin.sha256);
ck("existing exact 6c restore",F.foundationrestore.pin.git_blob==="6c2687255db826d7738b0284360124805c1c6b29"&&F.foundationrestore.text===F.restorehelper.text.split(F.c458.pin.sha256).join(F.df79.pin.sha256));
ck("seven source controls",N.sourceControls.length===7&&new Set(N.sourceControls.map(r=>r.path)).size===7);
for(let i=0;i<6;i++)ck("unchanged ancestor control "+i,eq(N.sourceControls[i],F.oldouter.value.staging.source_control_bindings[i]));
ck("current seventh control",N.sourceControls[6].sha256===F.df79.pin.sha256&&N.sourceControls[6].bytes===F.df79.pin.bytes&&N.sourceControls[6].control_path===C.controls+"/fixed_input/intake_after_scalar_moving622_v1.py");
ck("native gate exact",N.proofplan.value.runner_sha256===F.oldproofplan.value.runner_sha256&&N.proofplan.value.runner_path===F.oldproofplan.value.runner_path);
ck("native runtime and limits unchanged",eq(N.proofplan.value.runtime,F.oldproofplan.value.runtime)&&eq(N.proofplan.value.limits,F.oldproofplan.value.limits)&&eq(F.actualplan.value.runtime,F.oldproofplan.value.runtime)&&eq(F.actualplan.value.limits,F.oldproofplan.value.limits));
ck("preparation resource limits unchanged",eq(W.outer.value.limits,F.oldouter.value.limits));
for(let i=0;i<465;i++)ck("original evidence dictionary "+i,eq(N.proofplan.value.evidence[i],F.oldproofplan.value.evidence[i]));
for(let i=0;i<21;i++)ck("original support dictionary "+i,eq(N.proofplan.value.support_files[i],F.oldproofplan.value.support_files[i]));
ck("derived evidence and support counts",N.proofplan.value.evidence.length===486&&N.proofplan.value.support_files.length===28);
const accepted=F.actualmap.value;
for(const [position,a]of F.pairAPI.value.targets.entries()){
 const text=position?F.latesource.text:F.postsource.text,row=N.descriptor.value.targets[position],name=order[position];
 ck("source descriptor "+name,eq(pin(row),a.source)&&row.module===a.module&&row.namespace===a.namespace);
 ck("source imports "+name,eq([...text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),a.imports)&&eq(a.imports,N.targets[name].imports));
 ck("source options "+name,eq([...text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),a.options)&&eq(a.options,N.targets[name].options));
 ck("exact sole namespace "+name,eq([...text.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[a.namespace])&&eq([...text.matchAll(/^end (\S+)$/gm)].map(m=>m[1]),[a.namespace]));
 ck("no forbidden source tokens "+name,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(text));
 const printLines=[...text.matchAll(/^#print axioms (\S+)$/gm)];
 ck("source print order "+name,eq(printLines.map(m=>m[1]),row.print_order)&&printLines.every(m=>m.index<text.indexOf("end "+a.namespace)));
 ck("two public endpoints "+name,a.public_types.length===2&&eq(a.public_types.map(d=>a.namespace+"."+d.name),N.targets[name].endpoints));
 for(const d of a.declarations){ck("own body "+name+"."+d.name,text.slice(d.start_utf16,d.end_utf16)===d.definition);ck("own full type "+name+"."+d.name,text.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin));}
 for(const d of a.public_types)ck("complete original public type "+name+"."+d.name,F.pairgenuine.value.exact_public_types.some(r=>r.module===name&&r.name===d.name&&r.header===d.header));
 const suppliers={};for(const item of a.supplier_source_files){
  const candidates=Object.entries(accepted).filter(([m,r])=>r.source_sha256===item.pin.sha256).map(([m])=>m).concat(order.slice(0,position).filter(m=>N.targets[m].sha256===item.pin.sha256));
  ck("unique supplier "+name+" "+item.role,candidates.length===1);
  const body=Refs[item.pin.git_blob]?.text??(item.pin.git_blob===F.postsource.pin.git_blob?F.postsource.text:null);
  ck("complete supplier "+name+" "+item.role,typeof body==="string"&&eq(G.textPin(body),item.pin));
  suppliers[item.role]={module:candidates[0],pin:item.pin,text:body};
 }
 for(const d of a.complete_supplier_declarations){const p=suppliers[d.role];ck("supplier declaration "+name+" "+d.qualified_name,eq(d.source,p.pin)&&p.text.split(d.definition).length-1===1&&d.definition.startsWith(d.header));}
 for(const p of a.private_aliases){const s=suppliers[p.supplier.role];ck("private macro "+name+" "+p.name,text.slice(p.start_utf16,p.end_utf16)===p.text&&p.supplier_module===s.module&&s.text.split(p.supplier.definition).length-1===1&&p.supplier.private===true);}
 for(const p of a.projection_aliases||[]){ck("exact Foundation projection "+p.alias,text.slice(p.start_utf16,p.end_utf16)===p.text&&p.expected_qualified_projection==="_private."+foundation+".0.NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace."+p.field&&p.text.includes('.str "'+p.field+'"'));}
 for(const p of a.inherited_aliases){const owners=Object.values(suppliers).filter(r=>eq(r.pin,p.defining_source));ck("inherited private alias "+p.name,owners.length===1&&owners[0].text.split('macro "'+p.name+'"').length-1===1&&suppliers[p.supplier.role].text.includes(p.supplier.definition));}
 const visited=new Set(),pending=new Set();function visit(m){if(order.includes(m)){if(order.indexOf(m)>=position)throw Error("pending topology");if(pending.has(m))return;pending.add(m);N.targets[m].imports.forEach(visit);return;}if(visited.has(m))return;if(!accepted[m])throw Error("missing accepted dependency");visited.add(m);accepted[m].imports.filter(x=>x.startsWith("P196.")).forEach(visit);}
 a.imports.forEach(visit);
 ck("complete graph closure "+name,visited.size===102&&eq([...visited].sort(),row.required_project_dependency_names)&&eq([...pending],row.pending_same_cohort));
}
for(const r of N.bundle)ck("exact runtime bundle "+r.role,eq(G.textPin(r.file.text),r.file.pin)&&N.staticfile.value.bundle_files.some(x=>x.path==="bundle/"+r.path&&x.sha256===r.file.pin.sha256&&x.bytes===r.file.pin.bytes));
ck("bundle count and byte sum",N.bundle.length===21&&N.staticfile.value.bundle_bytes===N.bundle.reduce((s,r)=>s+r.file.pin.bytes,0));
ck("exact fresh writes derived",N.stage.fresh_data_write_count===24&&N.stage.fresh_write_count===31&&N.stage.evidence_copies.length===18);
ck("outer and driver binding",W.outer.value.runner.sha256===D.driver.pin.sha256&&W.outer.value.runner.bytes===D.driver.pin.bytes);
ck("static outer binding",eq(W.outer.value.staging,N.stage));
let forward=F.olddriver.text,reverse=D.driver.text;
for(const e of [...D.driverEdits].reverse()){ck("source inverse coordinates "+e.role,F.olddriver.text.slice(e.start,e.end)===e.before&&D.driver.text.slice(e.new_start,e.new_end)===e.after);forward=forward.slice(0,e.start)+e.after+forward.slice(e.end);reverse=reverse.slice(0,e.new_start)+e.before+reverse.slice(e.new_end);}
ck("complete driver forward and reverse",forward===D.driver.text&&reverse===F.olddriver.text);
function spans(text){const rows=[...text.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(m=>({name:m[1],start:m.index}));return rows.map((r,i)=>({...r,end:i+1<rows.length?rows[i+1].start:text.indexOf('\nif __name__',r.start)>=0?text.indexOf('\nif __name__',r.start):text.length}));}
const oldFunctions=spans(F.olddriver.text),newFunctions=spans(D.driver.text);
ck("all42 function names",oldFunctions.length===42&&eq(oldFunctions.map(r=>r.name),newFunctions.map(r=>r.name)));
let unchanged=0;for(let i=0;i<oldFunctions.length;i++){const a=oldFunctions[i],b=newFunctions[i],at=F.olddriver.text.slice(a.start,a.end),bt=D.driver.text.slice(b.start,b.end);ck("function signature "+a.name,at.split("\n")[0]===bt.split("\n")[0]);if(at===bt)unchanged++;else ck("complete declared function inverse "+a.name,D.driverEdits.some(e=>e.role==="function:"+a.name&&e.before.startsWith(at.trimEnd())&&e.after.startsWith(bt.trimEnd())));}
ck("31 full generic functions unchanged",unchanged===31);
let ap=F.partshelper.text;for(const s of D.assemblerDelta){ck("assembler exact literal "+s.before,ap.split(s.before).length-1===s.count);ap=ap.split(s.before).join(s.after);}ck("assembler complete fixed derivative",ap===D.assembler.text);
ck("exact67 retained parts",F.actualparts.value.parts.length===67&&F.actualparts.value.original_member_bytes===277294302&&F.actualparts.value.original_member_git_blob_created===false);
for(const [i,p]of F.actualparts.value.parts.entries())ck("part metadata "+i,p.offset===4194304*i&&p.path===C.original_prefix+"/original_member_parts/18011861910/packed/intake_delta_content.zip/part-"+String(i).padStart(3,"0")+".bin"&&p.bytes>0&&p.bytes<=4194304);
ck("parts byte sum",F.actualparts.value.parts.reduce((s,p)=>s+p.bytes,0)===277294302);
const sparse=[...W.workflow.text.matchAll(/^            \/(\S+)$/gm)].map(m=>m[1]);
ck("all124 exact checkout paths",eq(sparse,W.paths)&&new Set(W.paths).size===124);
ck("no whole opaque archive checkout",!W.paths.includes(F.actualparts.value.original_member_path)&&W.graft.every(r=>r.opaque?r.path.endsWith(".bin"):r.path.endsWith("PARTS.json")));
ck("workflow current outer hash",W.workflow.text.includes("FOUNDATION_PLAN_SHA256: '"+W.outer.pin.sha256+"'"));
ck("exact3 bounded phase commands",(W.workflow.text.match(/timeout --signal=TERM --kill-after=30s 1260s python3/g)||[]).length===3);
ck("first attempt and branch guard",W.workflow.text.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&W.workflow.text.includes("'refs/heads/"+C.branch+"'")&&D.driver.text.includes('repo == controls / "e8-postseven-late-foundation624-checkout"'));
ck("zero proof workflow",W.workflow.text.includes("proof_actions=0,runtime_downloads=0,original_accepted_proofs_retried=False,original_intake_main_calls=0,new_targets_uncompiled=True,new_acceptance_claimed=False"));
ck("full outcome/receipt preservation",["RESTORE_OUTCOME","PREPARE_OUTCOME","FREEZE_OUTCOME","ARCHIVE_OUTCOME","RECEIPT_OUTCOME"].every(k=>W.workflow.text.includes('test "$'+k+'" = success')));
for(const name of ["need","sha","unique","reject_constant","read_json","write_json","relative","digest","regular","pinned","exact_archive","clean_env","remaining","resource_limits","command","git","check_source","install_input_controls","first_attempt","prior_phase","exact_native_bundle","base_arguments","copy_file","inventory","scoped_endpoints","git_status","catalog_outputs","limited_source_command","reuse_maintenance_tests","source_maintenance","main"])ck("unchanged engine "+name,!D.driverEdits.some(e=>e.role==="function:"+name));
return {schema:"p196.e8.postseven-late-foundation624.source-preparer-static-checks.v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),scope:{source_only:true,compiler_calls:0,original_calls:0,opaque_body_reads:0,local_commit_reads:0,refs:0},unchanged_functions:unchanged};
})