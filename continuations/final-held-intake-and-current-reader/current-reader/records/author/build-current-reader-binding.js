return function build(I,H,E){
 const R=I.records,A={},pairs=[],checks=[];
 const cp=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function need(v,n){checks.push({check:n,pass:!!v});if(!v)throw Error(n);}
 function rec(p){const r=R[p];need(!!r,"input/"+p);need(eq(cp(H.pin(r.complete_utf8)),cp(r.identity)),"identity/"+p);return r;}
 function edit(p){
  const r=rec(p);let raw=r.complete_utf8;const spans=[];
  function replace(old,next,at){if(old===next)return;if(at===undefined){at=raw.indexOf(old);need(at>=0&&raw.indexOf(old,at+1)<0,p+"/unique-literal");}need(raw.slice(at,at+old.length)===old,p+"/exact-span");spans.push({offset_utf8:H.utf8(raw.slice(0,at)).length,before:old,after:next});raw=raw.slice(0,at)+next+raw.slice(at+old.length);}
  function set(pointer,value){const s=E.locations(raw)[pointer];need(!!s,p+"/pointer"+pointer);const indent=pointer.split("/").length-1;replace(raw.slice(s.start,s.end),JSON.stringify(value,null,2).replace(/\n/g,"\n"+"  ".repeat(indent)),s.start);}
  function append(key,value){need(!Object.hasOwn(JSON.parse(raw),key),p+"/new-field/"+key);const at=raw.lastIndexOf("\n}");need(at>=0,p+"/closing");replace("",",\n  "+JSON.stringify(key)+": "+JSON.stringify(value,null,2).replace(/\n/g,"\n  "),at);}
  function done(){const x={role:p,coordinate:"sequential UTF8 byte offsets",before:{identity:cp(r.identity),complete_utf8:r.complete_utf8},after:{identity:cp(H.pin(raw)),complete_utf8:raw},forward:spans,inverse:[...spans].reverse().map(s=>({offset_utf8:s.offset_utf8,before:s.after,after:s.before}))};pairs.push(x);A[p]={path:p,identity:x.after.identity,complete_utf8:raw};return A[p];}
  return {replace,set,append,done,raw:()=>raw};
 }
 function updatePin(e,p,pin){for(const k of ["bytes","sha256","git_blob"])e.set(p+"/"+k,pin[k]);}
 function currentMap(){return Object.fromEntries(Object.entries(A).map(([p,r])=>[R[p].identity.git_blob,r.identity]));}
 const escape=s=>s.replace(/~/g,"~0").replace(/\//g,"~1");
 function propagate(e,extra={}){
  const mappings={...currentMap(),...extra};
  function walk(o,p="",historical=false){
   if(!o||typeof o!=="object")return;
   const wanted=o.git_blob&&mappings[o.git_blob];
   if(!historical&&wanted&&typeof o.bytes==="number"&&typeof o.sha256==="string"){updatePin(e,p,wanted);return;}
   for(const[k,v]of Object.entries(o)){
    const h=historical||/^(preserved|predecessor|previous|historical)/.test(k)||k==="current_strict_consumer_context_successor";
    walk(v,p+"/"+escape(k),h);
   }
  }
  walk(JSON.parse(e.raw()));
 }
 const P={context:"inputs/sidecar-context-prerequisites.json",helper:"worker/checkpoint_output_accounting.py",core:"worker/account_union.py",wc:"worker/runtime-contract.json",wm:"worker/source-manifest.json",wp:"worker/worker-packet.json",boot:"outer/controls/account-and-render.bootstrap.template.py",workflow:"outer/.github/workflows/union-accounting.template.yml",auth:"outer/evidence/embedded-workflow-authenticator.py",prep:"outer/tests/test_preparation_mode.py",ctx:"outer/tests/test_context_fetch.py",oc:"outer/runtime-contract.json",recipe:"outer/templates/instantiation.recipe.json",om:"outer/source-manifest.json"};
 const newReader=cp(I.new_reader),oldHelper=rec(P.helper),oldCore=rec(P.core),oldContext=rec(P.context);
 let e=edit(P.context);e.set("/strict_consumer",newReader);e.done();
 e=edit(P.helper);
 const oldSource=oldHelper.complete_utf8.match(/^    "tools\/audit_checkpoints.py": (\{[^\n]+\}),$/m);
 need(!!oldSource,"exact-checkpoint-source-tuple");
 e.replace(oldSource[1],JSON.stringify(newReader).replace(/:/g,": ").replace(/,/g,", "));e.done();
 e=edit(P.core);e.replace('CHECKPOINT_HELPER_SHA = "'+oldHelper.identity.sha256+'"','CHECKPOINT_HELPER_SHA = "'+A[P.helper].identity.sha256+'"');e.done();
 const base={
  schema:"p196.current-Main31-reader-context-and-checkpoint-binding.v1",status:"SOURCE_ONLY_REVIEW_AND_ACTUAL_EXECUTION_PENDING",author_task:"/root/union_lean_inputs",
  predecessor_SOURCE:cp(I.predecessor_SOURCE),predecessor_context:cp(oldContext.identity),current_context:A[P.context].identity,
  predecessor_reader:cp(I.old_reader),strict_consumer:newReader,unchanged_sidecar:cp(I.sidecar),checkpoint_helper_predecessor_reader:cp(I.helper_old_reader),accepted_prior_reader_capacity_review:cp(I.capacity_review),
  checkpoint_helper:A[P.helper].identity,worker_core:A[P.core].identity,
  exact_preserved_domain:{original_contexts:8,selected_origin_tuples:127,original_documents:99,original_manifests:55,current_bindings:247},
  selection_rule:"This section and the active file/record catalogs select the current reader binding. Earlier generator/context/archival source descriptions retain their precise predecessor scope; no old runtime approval transfers.",
  final_DATA_requirements:{plan_field:"/required_runtime_source_contexts/sidecar_prerequisites",replace_input_alias:oldContext.identity.git_blob,with_input_alias:A[P.context].identity.git_blob,exact_current_descriptor:A[P.context].identity,duplicate_old_context_alias:false,actual_append:null},
  semantic_boundary:"The complete DocumentationTranslationProvenance class, all 18 methods and constructor/input identity predicates are literal. Main31 document_moves additionally requires exact preservation_changes aliases and installed migration.resolve agreement. This binding neither supplies that final map nor asserts final fit.",
  code_changes:"Only the reader identity tuple in prerequisite DATA and checkpoint SOURCES, the dependent CHECKPOINT_HELPER_SHA, and resulting source constants/pins change. All worker/helper/bootstrap function and fixture method bodies remain literal; existing workflow/authenticator strict-selector guards change only their selected manifest literal.",
  actual_SOURCE:null,actual_INPUT:null,actual_authority:null,actual_controller:null,actual_Python:null,actual_map:null,actual_final_candidate:null,actual_final_counts:null,actual_context_fit:null,actual_native31:null,actual_docs32:null,runtime_invocations:0,original_requests:0,canonical_or_ref_mutations:0
 };
 e=edit(P.wc);propagate(e);updatePin(e,"/checkpoint_sources/audit",newReader);e.append("current_main31_reader_binding",base);e.done();
 e=edit(P.wm);propagate(e);e.append("current_main31_reader_binding",base);e.done();
 e=edit(P.wp);
 const packet=JSON.parse(e.raw());
 for(let i=0;i<packet.records.length;i++){const row=packet.records[i],a=A["worker/"+row.path];if(a){e.set("/records/"+i+"/complete_utf8",a.complete_utf8);updatePin(e,"/records/"+i,a.identity);}}
 propagate(e);e.append("current_main31_reader_binding",{...base,current_worker_manifest:A[P.wm].identity});e.done();

 e=edit(P.boot);
 for(const[name,path]of [["SIDECAR_CONTEXT_PIN",P.context],["WORKER_PACKET",P.wp],["WORKER_MANIFEST",P.wm]])e.replace(name+" = "+JSON.stringify(cp(rec(path).identity)),name+" = "+JSON.stringify(A[path].identity));
 e.done();
 for(const path of [P.workflow,P.auth]){e=edit(path);e.replace(rec(P.wm).identity.git_blob,A[P.wm].identity.git_blob);e.done();}
 const fixtures=[];
 for(const path of [P.prep,P.ctx]){
  e=edit(path);
  e.replace('"bootstrap":"'+rec(P.boot).identity.sha256+'"','"bootstrap":"'+A[P.boot].identity.sha256+'"');
  e.replace('"workflow":"'+rec(P.workflow).identity.sha256+'"','"workflow":"'+A[P.workflow].identity.sha256+'"');
  e.replace("WORKER="+JSON.stringify(cp(rec(P.wm).identity)),"WORKER="+JSON.stringify(A[P.wm].identity));
  const r=e.done();fixtures.push({path,identity:r.identity,methods:9,all_method_bodies_literal:true});
 }
 const outer={...base,current_bootstrap:A[P.boot].identity,current_workflow:A[P.workflow].identity,current_authenticator:A[P.auth].identity,current_worker_packet:A[P.wp].identity,current_worker_manifest:A[P.wm].identity,source_fixture_suites:fixtures,
  workflow_rendering:"The existing four UNBOUND values remain unbound. Root must bind P196_BOOTSTRAP_SHA256 to the genuinely reviewed rendered current bootstrap. Only the strict worker-manifest source literal changes in the workflow and its complete retained authenticator."};
 function replaceCurrentText(e,p){
  const d=JSON.parse(e.raw());let v=d;for(const k of p.slice(1).split("/"))v=v[k];
  need(typeof v==="string","current-text/"+p);let next=v;
  for(const path of [P.wp,P.wm])next=next.split(rec(path).identity.git_blob).join(A[path].identity.git_blob);
  e.set(p,next);
 }
 e=edit(P.oc);propagate(e);replaceCurrentText(e,"/binding/binding_method");e.append("current_main31_reader_binding",outer);e.done();
 e=edit(P.recipe);propagate(e);replaceCurrentText(e,"/order/2/action");replaceCurrentText(e,"/order/6/action");
 e.set("/current_record_priority","Current files, known_template/known_worker, contract, strict worker bindings and current_main31_reader_binding select this generation. Earlier context/generator/archival descriptions retain their precise historical scope; no prior runtime approval transfers.");
 e.append("current_main31_reader_binding",{...outer,current_contract:A[P.oc].identity});e.done();
 e=edit(P.om);propagate(e);e.append("current_main31_reader_binding",{...outer,current_contract:A[P.oc].identity,current_recipe:A[P.recipe].identity});e.done();
 need(pairs.length===14,"exact-fourteen-whole-pairs");
 for(const p of [P.context,P.helper,P.core,P.workflow,P.auth])need(A[p].identity.bytes===rec(p).identity.bytes,"equal-byte-length/"+p);
 return {schema:"p196.current-reader-binding.builder-result.v1",changed:A,pairs,checks,selection:outer,paths:P,actual_Python:null,actual_runtime:null};
};