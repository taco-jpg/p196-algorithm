function checkIncomingThirdPreparation(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const checks=[];
function ck(name,pass,evidence){const x={name,pass:!!pass};if(evidence!==undefined)x.evidence=evidence;checks.push(x);if(!pass)throw Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function operands(text,callee,n){const at=text.indexOf(callee);if(at<0)throw Error("missing call "+callee);let p=at+callee.length;const out=[],clos={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(p<text.length&&/\s/.test(text[p]))p++;const start=p;if(p>=text.length)throw Error("missing operand");if("([{⟨".includes(text[p])){const stack=[text[p++]];while(stack.length&&p<text.length){const c=text[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==clos[c])throw Error("unbalanced operand");}if(stack.length)throw Error("unfinished operand");}else{while(p<text.length&&!/\s/.test(text[p])&&!")]}⟩".includes(text[p]))p++;}if(p===start)throw Error("empty operand");out.push(text.slice(start,p));}return out;}
for(const [name,x]of Object.entries(I.artifacts))ck("artifact pin "+name,eq(H.textPin(x.raw),x.pin),x.pin);
const Hf=JSON.parse(I.artifacts["native_handoff.json"].raw),A=JSON.parse(I.artifacts["source_archive.json"].raw),C=JSON.parse(I.artifacts["caller_metadata.json"].raw),D=JSON.parse(I.artifacts["dependencies.json"].raw);
ck("exact two modules",Hf.modules.length===2&&Hf.scope.new_modules===2&&C.total_modules===2);
ck("exact full5/6/5",eq(Hf.scope.full_arguments,[5,6,5])&&eq(C.full_arities,[5,6,5]));
ck("three public endpoints",Hf.scope.public_endpoints===3&&C.total_publics===3);
ck("sixteen total arguments",Hf.scope.explicit_arguments===16&&C.total_explicit_arguments===16);
ck("maximum six proposed stages",Hf.scope.maximum_proposed_stages===6&&Hf.scope.intake_boundaries.length===2);
ck("grouping unselected",Hf.scope.grouping===null);
ck("existing owner route",Hf.proposed_owner===365&&Hf.existing_reviewer===295&&Hf.preparer===388&&Hf.requested_by===370);
ck("inactive status",Hf.status==="INACTIVE_PENDING_EXTERNAL_PEER_AND_EXISTING_OWNER_RECONCILIATION");
ck("no old scope replacement",Hf.existing153_scope.unchanged===true&&Hf.existing153_scope.included===false&&Hf.existing153_scope.handoff==="d723212868a0ca7f1759881f8c9b628b7106c798");
ck("old handoff exact pin",I.old_handoff.pin.git_blob==="d723212868a0ca7f1759881f8c9b628b7106c798"&&eq(H.textPin(I.old_handoff.raw),I.old_handoff.pin));
const old=JSON.parse(I.old_handoff.raw);
ck("Foundation context literal",eq(Hf.context,old.context)&&eq(D.foundation_copy_candidate,old.context[0]));
ck("runtime identity literal",eq(Hf.runtime_identity,old.runtime_identity));
ck("Foundation exact source",Hf.context[0].source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ck("Foundation exact object",Hf.context[0].accepted_object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&Hf.context[0].accepted_object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
ck("Foundation exact copy authority",Hf.context[0].copy_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
ck("Foundation copy-only policy",Hf.context[0].policy.includes("Copy only")&&D.dependency_copy_policy.includes("No Foundation compile"));
for(const[k,v]of Object.entries(Hf.native_bindings))ck("global null "+k,v===null);
for(const b of Hf.module_native_bindings){ck("recognized module null record "+b.module,Hf.modules.some(x=>x.module===b.module));for(const[k,v]of Object.entries(b))if(k!=="module")ck(b.module+" null "+k,v===null);}
ck("module native bindings complete",Hf.module_native_bindings.length===2);
ck("runtime selection null",Hf.runtime_identity.current_selection===null&&Hf.runtime_identity.current_copy_receipt===null);
ck("registry reconciliation retained",Hf.existing_queue.status==="UNBOUND_REQUIRES_EXISTING_OWNER365_295_REGISTRY_RECONCILIATION"&&Hf.existing_queue.collision_policy.includes("Do not infer global zero"));
ck("bounded author attestation retained",Hf.author_provenance.source_author===388&&Hf.author_provenance.statement.includes("within this task")&&Hf.author_provenance.statement.includes("does not replace"));
ck("author source comparison not replayed",Hf.author.checks===268&&Hf.author.findings===14&&Hf.author.replayed_here===false);
ck("author source pins exact",eq(Hf.author_provenance.exact_sources,Hf.modules.map(m=>m.source)));
ck("peer externally pending",Hf.independent.status==="ASSIGNED_ACTIVE"&&Hf.independent.report===null&&Hf.independent.reproduction===null&&Hf.independent.replayed_here===false);
ck("late binding immutable",Hf.independent.late_binding_policy.includes("separate immutable")&&Hf.independent.late_binding_policy.includes("historical pending"));
ck("new source history retained",Hf.preserved_history.source_constructions===1&&Hf.preserved_history.source_comparisons===1&&Hf.preserved_history.source_changes===0&&Hf.preserved_history.audit_changes===0&&Hf.preserved_history.preexecution_checker_edits===2);
ck("source report absence explicit",C.total_source_reports===0);
ck("three imported reports",C.total_imported_audit_reports===3);
ck("four exact archive files",A.files.length===4);
ck("minimum not in scope",A.minimum9147_included===false&&D.root_minimum.included===false&&Hf.separate_ready_notice.root_minimum9147_included===false);
ck("old153 not in archive",A.old153_included===false&&A.files.every(x=>x.git_blob!=="1536928b34a1da06eb275c0d854b9d8a664fe80a"));
let auditArgs=0;
const perModule=[];
for(let j=0;j<Hf.modules.length;j++){
 const m=Hf.modules[j],af=A.files.find(x=>x.module===m.module&&x.kind==="source"),aa=A.files.find(x=>x.module===m.module&&x.kind==="imported_audit"),cm=C.modules[j],dm=D.modules[j];
 ck(m.module+" archive source",!!af&&eq(H.textPin(af.raw),m.source));
 ck(m.module+" archive audit",!!aa&&eq(H.textPin(aa.raw),m.audit));
 ck(m.module+" exact frozen source",m.source.git_blob===I.expected_sources[j]);
 ck(m.module+" exact frozen audit",m.audit.git_blob===I.expected_audits[j]);
 const imports=af.raw.match(/^import .+$/gm)||[];
 ck(m.module+" literal import",eq(imports,m.imports.map(x=>"import "+x)));
 ck(m.module+" exact expected import",eq(m.imports,[j===0?"P196.Foundations.LychrelDigitSums":Hf.modules[0].module]));
 ck(m.module+" audit imports same module",(aa.raw.match(/^import .+$/gm)||[]).join("\n")==="import "+m.module);
 ck(m.module+" public count",(af.raw.match(/^theorem /gm)||[]).length===m.publics.length&&cm.source_public_count===m.publics.length);
 ck(m.module+" private count",(af.raw.match(/^private theorem /gm)||[]).length===m.source_private_count&&cm.source_private_count===m.source_private_count);
 ck(m.module+" zero source reports",(af.raw.match(/^#print axioms /gm)||[]).length===0&&m.source_reports===0);
 ck(m.module+" imported audit reports",(aa.raw.match(/^#print axioms /gm)||[]).length===m.imported_audit_reports);
 ck(m.module+" proposed paths only",m.path_status==="PROPOSED_ONLY_NOT_INSTALLED"&&m.current_object===null&&m.current_copy_receipt===null);
 ck(m.module+" intake boundary",Hf.scope.intake_boundaries[j].module===m.module&&eq(Hf.scope.intake_boundaries[j].source,m.source)&&eq(Hf.scope.intake_boundaries[j].audit,m.audit));
 ck(m.module+" separate three-stage proposal",eq(Hf.scope.intake_boundaries[j].proposed_stages,["source_compile","same_resulting_object_kernel_replay","complete_imported_audit"])&&Hf.scope.intake_boundaries[j].selection===null&&Hf.scope.intake_boundaries[j].activation===null);
 ck(m.module+" dependencies same source",dm.module===m.module&&eq(dm.source,m.source)&&eq(dm.audit,m.audit));
 ck(m.module+" no Prefix dependency",dm.requires_prefix_obstruction===false&&imports.every(x=>!x.includes("PrefixObstruction")));
 const starts=[...aa.raw.matchAll(/^example\b/gm)].map(x=>x.index);
 ck(m.module+" complete example count",starts.length===m.publics.length);
 const publics=[];
 m.publics.forEach((e,k)=>{
  const local=e.name.split(".").at(-1),sig=U.signature(af.raw,local),segment=aa.raw.slice(starts[k],k+1<starts.length?starts[k+1]:aa.raw.length),as=U.signature(segment,"","example");
  ck(e.name+" full source type",ws(sig.source_type)===ws(e.type)&&sig.names.length===e.arity);
  ck(e.name+" full imported type",ws(as.source_type)===ws(sig.source_type));
  const args=operands(segment,"@"+e.name,e.arity);ck(e.name+" applied full arguments",eq(args,sig.names));
  ck(e.name+" fully qualified query",aa.raw.includes("#print axioms "+e.name));
  auditArgs+=args.length;publics.push({name:e.name,arity:e.arity,args});
 });
 perModule.push({module:m.module,publics,stages:3,current_object:null});
}
ck("exact actual-to-generic pending object",D.modules[1].required_exact_project_context[0].module===Hf.modules[0].module&&eq(D.modules[1].required_exact_project_context[0].source,Hf.modules[0].source)&&D.modules[1].required_exact_project_context[0].accepted_object===null&&D.modules[1].required_exact_project_context[0].current_copy_receipt===null);
ck("generic Foundation copy pending",D.modules[0].required_exact_project_context[0].current_copy_receipt===null);
ck("all sixteen imported arguments",auditArgs===16);
ck("whole P196 undecided",Hf.whole_P196==="UNDECIDED");
return {schema:"incoming-one-seven-third-disabled-packaging-report-v1",status:"PASS_INACTIVE_PREPARATION_ONLY",checks:checks.length,findings:[{id:"P1",text:"Two exact source/audit boundaries retain full5 and full6/5 independently."},{id:"P2",text:"Generic imports only accepted Foundation; actual imports only the new generic."},{id:"P3",text:"The actual object's generic dependency remains pending, with no object or current-copy identity fabricated."},{id:"P4",text:"Three proposed stages per module are not an allocation, controller plan, queue reservation or cohort decision."},{id:"P5",text:"All new execution, claim, controller, object, attempt and cost bindings remain null."},{id:"P6",text:"Existing153/d723 and all other native ledgers remain unchanged; exact owner reconciliation is required."},{id:"P7",text:"The source author's bounded no-invocation attestation is preserved without asserting a global zero-attempt census."},{id:"P8",text:"The independent387 receipt is external and pending; the separate minimum is outside this scope."}],modules:perModule,total_arguments:16,total_proposed_stages:6,check_details:checks,author_math_replayed:false,old_math_replayed:false,native:null,activation:null};
}