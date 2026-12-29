return function check(I,O,H){
 const checks=[],details={},cp=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),R=I.records,A=O.changed,P=O.paths,S={...R,...A};
 function ck(ok,name){checks.push({check:name,pass:!!ok});if(!ok)throw Object.assign(Error(name),{checks});}
 function hash(raw,p,name){ck(eq(cp(H.pin(raw)),cp(p)),name);}
 function join(a,b,c){const r=new Uint8Array(a.length+b.length+c.length);r.set(a);r.set(b,a.length);r.set(c,a.length+b.length);return r;}
 function same(a,b){return a.length===b.length&&a.every((v,i)=>v===b[i]);}
 function apply(raw,spans,name){let b=H.utf8(raw);for(const[i,s]of spans.entries()){const x=H.utf8(s.before),y=H.utf8(s.after);ck(Number.isSafeInteger(s.offset_utf8)&&s.offset_utf8>=0,name+"/"+i+"/offset");ck(same(b.slice(s.offset_utf8,s.offset_utf8+x.length),x),name+"/"+i+"/whole-preimage");b=join(b.slice(0,s.offset_utf8),y,b.slice(s.offset_utf8+x.length));}return b;}
 for(const[p,r]of Object.entries(R))hash(r.complete_utf8,r.identity,"before/"+p);
 ck(Object.keys(R).length===57&&Object.keys(A).length===14&&O.pairs.length===14,"57-current-roles14-changed-pairs");
 for(const pair of O.pairs){
  const p=pair.role;ck(pair.before.complete_utf8===R[p].complete_utf8&&pair.after.complete_utf8===A[p].complete_utf8,p+"/exact-selected-pair");
  hash(pair.after.complete_utf8,pair.after.identity,p+"/after-identity");
  ck(same(apply(pair.before.complete_utf8,pair.forward,p+"/forward"),H.utf8(pair.after.complete_utf8)),p+"/whole-forward");
  ck(same(apply(pair.after.complete_utf8,pair.inverse,p+"/inverse"),H.utf8(pair.before.complete_utf8)),p+"/whole-inverse");
 }
 for(const[p,r]of Object.entries(R))if(!A[p])ck(S[p].complete_utf8===r.complete_utf8,"literal-role/"+p);
 function doc(p){return JSON.parse(S[p].complete_utf8);}
 function identity(v,path,name){ck(eq(cp(v),cp(S[path].identity)),name);}
 const beforeContext=JSON.parse(R[P.context].complete_utf8),context=doc(P.context),bcopy=JSON.parse(JSON.stringify(beforeContext)),acopy=JSON.parse(JSON.stringify(context));
 delete bcopy.strict_consumer;delete acopy.strict_consumer;ck(eq(bcopy,acopy),"descriptor-all-other-decoded-fields-literal");
 ck(O.pairs.find(p=>p.role===P.context).forward.length===1,"descriptor-one-whole-object-span");
 ck(eq(cp(context.strict_consumer),cp(I.new_reader)),"descriptor-current-reader");
 ck(context.context_count===8&&context.contexts.length===8,"eight-contexts");
 ck(context.original_document_count===99&&context.original_manifest_count===55&&context.original_manifests.length===55,"99-docs55-manifests");
 ck(context.selected_post_baseline_origin_count===127&&context.contexts.reduce((n,c)=>n+c.selected_original_tuples.length,0)===127,"127-exact-origin-tuples");
 hash(I.sidecar_raw,I.sidecar,"sidecar-whole-identity");const sidecar=JSON.parse(I.sidecar_raw),man={};let preserved=0;
 for(const[p,d]of Object.entries(sidecar.documents)){if(d.preserved_original)preserved++;for(const[k,v]of Object.entries(d.manifests)){if(man[k])ck(eq(man[k],v),"reused-exact-manifest/"+k);man[k]=v;}}
 ck(Object.keys(sidecar.documents).length===99&&preserved===93&&Object.keys(man).length===55,"sidecar99-plus93-plus55");
 ck(99+preserved+Object.keys(man).length===247,"247-bindings");
 ck(eq(cp(context.sidecar),cp(I.sidecar))&&eq(context.archive,beforeContext.archive),"literal-sidecar-and-declared-archive");
 for(const p of [P.helper,P.core,P.boot,P.prep,P.ctx]){
  const old=R[p].complete_utf8,neu=A[p].complete_utf8,k=old.indexOf("\ndef ");
  ck(k>=0&&neu.slice(neu.indexOf("\ndef "))===old.slice(k),p+"/complete-function-and-method-suffix-literal");
  details[p]={top_level_definitions:(old.match(/^def \w+\(/gm)||[]).length,test_methods:(old.match(/^    def test_\w+\(/gm)||[]).length};
 }
 ck((R[P.helper].complete_utf8.match(/^def \w+\(/gm)||[]).length===8,"eight-helper-functions-literal");
 ck((R[P.core].complete_utf8.match(/^def \w+\(/gm)||[]).length===64,"64-core-functions-literal");
 for(const[p,n]of [["worker/test_union_accounting.py",20],["worker/test_checkpoint_output_accounting.py",16],[P.prep,9],[P.ctx,9]]){
  ck((S[p].complete_utf8.match(/^    def test_\w+\(/gm)||[]).length===n,p+"/exact-method-count");
  if(p.startsWith("worker/"))ck(S[p].complete_utf8===R[p].complete_utf8,p+"/whole-fixture-literal");
 }
 const helperTuple=JSON.parse(A[P.helper].complete_utf8.match(/^    "tools\/audit_checkpoints.py": (\{[^\n]+\}),$/m)[1]);
 ck(eq(cp(helperTuple),cp(I.new_reader)),"checkpoint-SOURCES-current-reader");
 ck(A[P.core].complete_utf8.includes('CHECKPOINT_HELPER_SHA = "'+A[P.helper].identity.sha256+'"'),"core-selected-helper-hash");
 for(const[p,n]of [[P.helper,1],[P.core,1],[P.boot,3],[P.workflow,1],[P.auth,1],[P.prep,3],[P.ctx,3]])ck(O.pairs.find(x=>x.role===p).forward.length===n,p+"/exact-source-span-count");
 const wm=doc(P.wm),wp=doc(P.wp),wc=doc(P.wc),oc=doc(P.oc),recipe=doc(P.recipe),om=doc(P.om);
 for(const[path,pin]of Object.entries(wm.files))identity(pin,"worker/"+path,"worker-manifest/"+path);
 ck(Object.keys(wm.files).length===14&&wp.records.length===15,"worker14-files15-records");
 for(const r of wp.records){const p="worker/"+r.path;ck(r.complete_utf8===S[p].complete_utf8,"worker-packet/whole/"+r.path);identity(r,p,"worker-packet/pin/"+r.path);}
 identity(wp.source_manifest,P.wm,"worker-packet/source-manifest");
 identity(wp.current_strict_archival_owner_successor.current_manifest,P.wm,"worker-packet/current-manifest");
 identity(wc.source.worker,P.core,"worker-contract/core");identity(wc.source.checkpoint_output_helper,P.helper,"worker-contract/helper");
 ck(eq(cp(wc.checkpoint_sources.audit),cp(I.new_reader)),"worker-contract/current-reader");
 for(const[name,path]of [["SIDECAR_CONTEXT_PIN",P.context],["WORKER_PACKET",P.wp],["WORKER_MANIFEST",P.wm]]){
  const line=A[P.boot].complete_utf8.split("\n").find(s=>s.startsWith(name+" = "));ck(!!line,"bootstrap-line/"+name);const v=JSON.parse(line.slice(name.length+3));identity(v,path,"bootstrap/"+name);
 }

 const currentManifest=A[P.wm].identity,oldManifest=R[P.wm].identity;
 for(const p of [P.workflow,P.auth]){
  ck(A[p].complete_utf8===R[p].complete_utf8.replace(oldManifest.git_blob,currentManifest.git_blob),p+"/only-strict-manifest-selector");
  ck(!A[p].complete_utf8.includes(oldManifest.git_blob)&&A[p].complete_utf8.split(currentManifest.git_blob).length===2,p+"/one-current-selector");
 }
 const workflow=A[P.workflow].complete_utf8;
 for(const key of ["P196_CONTROL_BRANCH","P196_BOOTSTRAP_SHA256","P196_ACTIVATION_SHA256","P196_WORKER_REVIEW_GIT_BLOB"])ck(workflow.includes(key+": 'UNBOUND'"),"workflow-null-render/"+key);
 for(const p of [P.prep,P.ctx]){
  const raw=A[p].complete_utf8,pins=JSON.parse(raw.match(/^PINS = (\{[\s\S]*?\})/m)[1]),worker=JSON.parse(raw.match(/^WORKER=(\{[^\n]+\})$/m)[1]);
  ck(pins.bootstrap===A[P.boot].identity.sha256&&pins.workflow===A[P.workflow].identity.sha256,"fixture-PINS/"+p);
  ck(pins.prior===S["outer/tests/fixtures/prior-capacity-preparation.bootstrap.py"].identity.sha256,"fixture-prior/"+p);
  ck(eq(cp(worker),cp(currentManifest)),"fixture-worker/"+p);
  for(const opt of ["--bootstrap","--prior-bootstrap","--workflow"])ck(raw.includes(opt),"fixture-cli/"+p+"/"+opt);
 }
 for(const[path,pin]of Object.entries(om.files))identity(pin,"outer/"+path,"outer-manifest/"+path);
 ck(Object.keys(om.files).length===14,"outer14-files");
 identity(om.current_complete_worker_packet,P.wp,"outer/current-worker-packet");identity(om.current_worker_manifest,P.wm,"outer/current-worker-manifest");
 identity(oc.existing_source.complete_worker_packet,P.wp,"contract/worker-packet");identity(oc.existing_source.manifest,P.wm,"contract/worker-manifest");identity(oc.existing_source.worker,P.core,"contract/core");identity(oc.existing_source.bootstrap_template,P.boot,"contract/bootstrap");
 identity(oc.hosted_controls.exactly_three_files[1].template,P.boot,"hosted/bootstrap");
 identity(recipe.known_worker.packet,P.wp,"recipe/packet");identity(recipe.known_worker.manifest,P.wm,"recipe/manifest");identity(recipe.known_template.bootstrap,P.boot,"recipe/bootstrap");identity(recipe.contract,P.oc,"recipe/contract");
 for(const[i,suite]of recipe.new_source_fixture_plan.suites.entries()){const p=i===0?P.prep:P.ctx;identity(suite.identity,p,"recipe/fixture/"+i);ck(suite.methods===9,"recipe/9-methods/"+i);}
 for(const p of [P.wc,P.wm,P.wp,P.oc,P.recipe,P.om]){
  const d=doc(p),sel=d.current_main31_reader_binding;ck(!!sel,p+"/explicit-current-selection");
  ck(eq(cp(sel.current_context),cp(A[P.context].identity))&&eq(cp(sel.strict_consumer),cp(I.new_reader)),p+"/current-reader-context");
  ck(sel.final_DATA_requirements.replace_input_alias===R[P.context].identity.git_blob&&sel.final_DATA_requirements.with_input_alias===A[P.context].identity.git_blob&&sel.final_DATA_requirements.actual_append===null,p+"/explicit-unapplied-DATA-alias");
  ck(sel.exact_preserved_domain.original_contexts===8&&sel.exact_preserved_domain.selected_origin_tuples===127&&sel.exact_preserved_domain.current_bindings===247,p+"/preserved-context-domain");
  for(const k of ["actual_SOURCE","actual_INPUT","actual_authority","actual_controller","actual_Python","actual_map","actual_final_candidate","actual_final_counts","actual_context_fit","actual_native31","actual_docs32"])ck(sel[k]===null,p+"/null/"+k);
  for(const k of ["runtime_invocations","original_requests","canonical_or_ref_mutations"])ck(sel[k]===0,p+"/zero/"+k);
  if(p.startsWith("outer/")){identity(sel.current_bootstrap,P.boot,p+"/selected-bootstrap");identity(sel.current_workflow,P.workflow,p+"/selected-workflow");identity(sel.current_worker_packet,P.wp,p+"/selected-packet");identity(sel.current_worker_manifest,P.wm,p+"/selected-manifest");}
  const old=JSON.parse(R[p].complete_utf8);
  for(const k of Object.keys(old).filter(k=>/^(preserved|predecessor|previous|historical)/.test(k)||k==="current_strict_consumer_context_successor"))ck(eq(old[k],d[k]),p+"/historical-section/"+k);
 }
 ck(recipe.order[2].action.includes(A[P.wp].identity.git_blob)&&recipe.order[2].action.includes(A[P.wm].identity.git_blob),"recipe-step3-current");
 ck(recipe.order[6].action.includes(A[P.wm].identity.git_blob)&&!recipe.order[6].action.includes(oldManifest.git_blob),"recipe-step7-current-preserves-documentary-fix");
 const rp=I.reader_pair;
 hash(rp.complete_before_utf8,rp.before_identity,"Main31/full-before");hash(rp.complete_after_utf8,rp.after_identity,"Main31/full-after");
 ck(eq(cp(rp.before_identity),cp(I.old_reader))&&eq(cp(rp.after_identity),cp(I.new_reader)),"Main31/exact476169-to-c912");
 const fs=rp.sequential_utf8_spans.map(s=>({offset_utf8:s.offset_utf8,before:s.removed_utf8,after:s.inserted_utf8}));
 ck(fs.length===4,"Main31/four-exact-spans");
 ck(same(apply(rp.complete_before_utf8,fs,"Main31/forward"),H.utf8(rp.complete_after_utf8)),"Main31/whole-forward");
 ck(same(apply(rp.complete_after_utf8,[...fs].reverse().map(s=>({offset_utf8:s.offset_utf8,before:s.after,after:s.before})),"Main31/inverse"),H.utf8(rp.complete_before_utf8)),"Main31/whole-inverse");
 const cls=I.class_body;
 ck(H.utf8(cls).length===27525&&rp.complete_before_utf8.includes(cls)&&rp.complete_after_utf8.includes(cls),"Main31/complete27525-class-literal");
 const methods=[...cls.matchAll(/^    def (\w+)\(/gm)].map(x=>x[1]);ck(methods.length===18,"Main31/18-class-methods-literal");details.reader_class={identity:H.pin(cls),methods};
 for(const text of ["MAX_MIGRATION_BYTES = 160 * 1024 ** 2","MAX_DOCUMENTS = 8192"])ck(cls.includes(text),"constructor-cap/"+text);
 hash(I.helper_old_reader_raw,I.helper_old_reader,"helper-old3804-whole-reader");
 ck(same(apply(I.helper_old_reader_raw,[I.capacity_span],"accepted-capacity"),H.utf8(rp.complete_before_utf8)),"3804-to476169-exact-preaccepted-capacity");
 ck(I.capacity_span.before==="28"&&I.capacity_span.after==="60"&&I.capacity_span.offset_utf8===8562,"only-128-to160-prior-capacity-literal");
 ck(I.capacity_review.git_blob==="c2b5a2a0c5949adc467907c64b8a177a31b0cd9f","prior-capacity-review-reused");
 const moves=I.document_moves;
 for(const t of ['"docs/audit/preservation_changes.json"','value.get("document_aliases", value.get("path_mappings", []))',"if migration.present and migration.resolve(old) != new:","old in moves or new in destinations or old in destinations or new in moves or old == new"])ck(moves.includes(t),"Main31/document-move-gate/"+t);
 ck(rp.complete_after_utf8.includes("from source_coverage import document_moves")&&rp.complete_after_utf8.includes("moved_documents = document_moves(ROOT)"),"Main31/actual-document-move-call");
 ck(rp.complete_after_utf8.includes('rows[-1]["declared_path"] = target'),"Main31/declared-historical-path-retained");
 for(const key of ["MAP_PIN","CONTROL_SHA","MAX_MAP","MAX_TRACKED","MAX_CHANGES","MAX_COMPONENTS","MAX_SECONDS","RETAIN_SECONDS"]){const a=R[P.core].complete_utf8,b=A[P.core].complete_utf8;const line=a.split("\n").find(s=>s.startsWith(key+" = "));ck(!!line&&b.includes(line),"literal-worker-cap-or-binding/"+key);}
 for(const key of ["MAX_INPUT","MAX_INPUT_TOTAL","MAX_GIT_JSON","MAX_CUSTODY_FILES","MAX_SOURCE_CONTEXTS","MAX_SELECTED_PREIMAGES"]){const line=R[P.boot].complete_utf8.split("\n").find(s=>s.startsWith(key+" = "));if(line)ck(A[P.boot].complete_utf8.includes(line),"literal-bootstrap-cap/"+key);}
 const total=O.pairs.reduce((n,p)=>n+p.forward.length,0);ck(total===176,"176-forward-and-inverse-spans");
 return {schema:"p196.current-reader-binding.static-checks.v1",status:"PASS_SOURCE_ONLY",required_checks:checks.length,failed:checks.filter(x=>!x.pass).length,checks,details,selected_roles:57,changed_roles:14,whole_pairs:14,forward_spans:total,inverse_spans:total,reused_prior_builder_checks:O.checks.length,actual_Python:null,actual_runtime:null,actual_map:null,actual_fit:null};
};