const {sha256,utf8,inspectLeanSource}=H;
const checks=[];
function check(name,value,detail=null){checks.push({name,pass:!!value,detail});}
function read(path){if(!(path in files))throw new Error("missing "+path);return files[path];}
const source=read("RootEightPhaseFortyThreeThreeRefinement.lean");
const context=JSON.parse(read("author_context.json"));
const deps=JSON.parse(read("dependency_bindings.json"));
const headers=JSON.parse(read("complete_headers.json"));
const definitions=JSON.parse(read("complete_definitions.json"));
const api=JSON.parse(read("api_contracts.json"));
const macros=JSON.parse(read("private_macro_contracts.json"));
const core=JSON.parse(read("accepted_context/core592.json"));
const reg=JSON.parse(read("endpoint_registry.json"));
check("subject SHA256",sha256(source)===context.source.sha256);
check("subject UTF8 bytes",utf8(source).length===context.source.bytes);
check("subject registry source",reg.source_sha256===context.source.sha256&&reg.source_bytes===context.source.bytes);
check("complete header extraction",JSON.stringify(inspectLeanSource(source))===JSON.stringify(headers));
check("two endpoints",headers.audits.length===2&&reg.endpoints.length===2);
check("eight full public/private headers",Object.keys(headers.declarations).length===8);
check("six full definitions",definitions.length===6);
check("four exact imports",headers.imports.length===4);
check("core count",core.accepted_count===592&&core.pairs.length===592);
check("core exact digest",sha256(read("accepted_context/core592.json"))===deps.author_context.core_sha256);
check("twenty-one full source snapshots",deps.full_support_sources.length===21);
let accepted=0,pending=0;
for(const e of deps.full_support_sources){
 const path="support/"+e.module.split(".").pop()+".lean.txt";
 const body=read(path);
 check("support SHA "+e.module,sha256(body)===e.sha256);
 check("support bytes "+e.module,utf8(body).length===e.utf8_bytes);
 if(e.accepted_tuple){
  accepted++;
  const p=core.pairs.find(x=>x.module===e.module);
  check("accepted source "+e.module,p&&p.source_sha256===e.sha256);
  check("accepted pair/imports "+e.module,JSON.stringify(p)===JSON.stringify(e.accepted_tuple));
 }else{
  pending++;
  check("only719 pending "+e.module,e.module.endsWith("RootEightPhaseFortyThreeThreeSources"));
  check("pending absent from core "+e.module,!core.pairs.some(x=>x.module===e.module));
 }
}
check("accepted/pending partition",accepted===20&&pending===1);
check("thirty-one full APIs",api.length===31);
for(const a of api){
 const e=deps.full_support_sources.find(x=>x.module===a.module);
 const body=read("support/"+a.module.split(".").pop()+".lean.txt");
 check("API whole declaration "+a.name,body.includes(a.full_text));
 check("API source pin "+a.name,e&&e.sha256===a.source_sha256&&e.git_blob===a.source_git_blob);
}
check("four private aliases",macros.length===4);
for(const m of macros){
 const caller=m.declaring_module===context.source.module?source:read("support/"+m.declaring_module.split(".").pop()+".lean.txt");
 const target=read("support/"+m.target_module.split(".").pop()+".lean.txt");
 check("macro full source "+m.macro,caller.includes(m.full_text));
 check("macro full target "+m.macro,target.includes(m.target_full_declaration));
 check("macro target module "+m.macro,m.full_text.includes(m.target_module));
 check("macro target name "+m.macro,m.full_text.includes("."+m.target_name));
}
for(const d of definitions)check("own complete definition "+d.name,source.includes(d.full_text));
for(const [name,d]of Object.entries(headers.declarations)){
 check("own full header "+name,source.includes(d.header));
 check("own header offset "+name,source.slice(d.start,d.start+d.header.length)===d.header);
}
for(const e of reg.endpoints){
 check("endpoint full header "+e.name,headers.declarations[e.name].header===e.header);
 check("endpoint exact audit "+e.name,headers.audits.includes(e.name));
}
const parent=read("support/RootEightPhaseFortyThreeThreeSources.lean.txt");
const parentHeaders=inspectLeanSource(parent).declarations;
const oldHeader=parentHeaders["UniformCapLeftTailDynamics.PhaseFortyThreeThreeSources.returning_phase43_three_sources"].header;
const newHeader=headers.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeThreeRefinement.returning_phase43_three_refinement"].header;
function result(h){return h.slice(h.lastIndexOf(" :\n")+3,h.lastIndexOf(":=")).trim().replace(/\s+/g," ");}
check("literal five-predicate parent result prefix",result(newHeader).startsWith(result(oldHeader)+" ∧ "));
check("same original five constructors",source.includes("⟨hbase.1,hbase.2.1,hbase.2.2.1,hbase.2.2.2.1,hbase.2.2.2.2,"));
check("same L actual suffix",source.includes("let L := (Q 43).tail.tail"));
check("same C actual suffix",source.includes("let C := (Q 41).tail.tail"));
check("same A actual suffix",source.includes("let A := (Q 39).tail.tail"));
check("same U identification",source.includes("have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2"));
check("parent ThreeSources retained",source.includes("have hthreeKeep := hthree")&&source.includes("⟨hthreeKeep,hres40,hres42"));
check("parent native remains pending",context.parent719857.native_status==="PENDING_AS_LAST_REPORTED_BY_ROOT");
check("whole terminal10",source.includes("phase40ThreeResidual B=C++[10]"));
check("whole terminal4",source.includes("phase42ThreeResidual N=L++[4]"));
check("whole terminal16",source.includes("(8::U)++[16]"));
check("actual phase46 terminal14",source.includes("aligned U 0 1++[14]"));
check("actual low0 after C",source.includes("have haq : a/10=0")&&source.includes("D=N152CarrySeparation.NeutralRunInverse.aligned P 0 1"));
check("actual C reverse0",source.includes("(hCr : exitCarry C.reverse 1=0)"));
check("actual C forward1",source.includes("(hCf : exitCarry C 0=1)"));
check("actual P forward1",source.includes("have hPf : exitCarry P 0=1"));
check("B empty terminal8/10 boundary",source.includes("have hbad : (8:Nat)=10"));
check("C nonempty full length",source.includes("have hCne : C≠[]"));
check("N and L nonempty",source.includes("have hNne : N≠[]")&&source.includes("have hLne : L≠[]"));
check("P and D nonempty",source.includes("have hPne : P≠[]")&&source.includes("have hDne : D≠[]"));
check("inherited phase40 factor reused",source.includes("have hfactor := ffba_three_refinement_phase40_factor B hBr"));
check("inherited phase40 upper reused",source.includes("phase40_twelve_source_head_upper B C hB hmap"));
check("minimal scalar low split",source.includes("by_cases hnlow : n<10"));
check("neutral9 distinct branch",source.includes("by_cases hn9 : n=9"));
check("high quotient retained",source.includes("have hr1 : r=1 := by omega"));
check("no proof holes",!/\b(sorry|admit)\b/.test(source));
check("no added axioms",!/(^|\n)\s*(axiom|unsafe|opaque)\s/.test(source));
check("no native_decide/external evaluation",!/\b(native_decide|run_tac|run_elab|eval)\b/.test(source));
for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
 check("unchanged option "+option,source.includes(option)&&parent.includes(option));
const receipt=JSON.parse(read("accepted_context/upper590/receipt.json"));
const row=core.pairs.find(x=>x.module.endsWith("RootEightPhaseFortyThreeFourTailUpper"));
check("existing590 receipt source",receipt.source_sha256===row.source_sha256);
check("existing590 receipt object",receipt.olean_sha256===row.object_sha256);
check("existing590 original passed",receipt.passed===true&&receipt.source_unchanged===true);
check("existing590 compile/replay original",receipt.steps.length===2&&receipt.steps.every(x=>x.exit_code===0));
check("existing590 audit count",receipt.axiom_audit_passed===true&&Object.keys(receipt.axioms).length===2);
check("existing590 receipt exact pin",sha256(read("accepted_context/upper590/receipt.json"))==="f3e192ef162da3c8848b483ae5493ff043ae2e5081518892900d15003cdaf196");
check("all author execution counters zero",["compiler_calls","checker_calls","proof_replays","object_reads","archive_reads","numerical_census_calls","ref_mutations"].every(k=>context[k]===0));
const parentPeer=JSON.parse(read("adopted_parent/root_full_peer.json"));
check("adopted parent Root peer exact",sha256(read("adopted_parent/root_full_peer.json"))==="1a8c86fe3533ce0347d49283df4e2da7bc60b583cecc330626b0cc783c6b2d7d");
check("adopted peer same parent source",parentPeer.source.sha256===sha256(parent)&&parentPeer.source.bytes===utf8(parent).length);
check("adopted full193 static review",parentPeer.status==="PASS_COMPLETE_SOURCE_REVIEW_NATIVE_PENDING"&&parentPeer.independent_scope.automated_checks===193&&parentPeer.independent_scope.source_changed===false);
check("adopted peer both full endpoints",parentPeer.endpoints.length===2&&parentPeer.endpoints.every(e=>Object.entries(parentHeaders).some(([n,d])=>n.endsWith("."+e.name)&&d.header===e.header)));
const errors=checks.filter(c=>!c.pass);
return {schema:"p196-author-source-data-validation/v1",status:errors.length?"FAIL":"PASS",checks_passed:checks.length-errors.length,checks_total:checks.length,failed:errors,checks,compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,archive_reads:0,scalar_enumeration_calls:0};
