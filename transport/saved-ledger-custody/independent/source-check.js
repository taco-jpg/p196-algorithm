return function(H,SOURCEraw,INDEXraw,HANDOFFraw,F,P) {
 const checks=[],ok=(v,n)=>{checks.push({check:n,passed:!!v});if(!v)throw Error(n);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ip=(raw,p)=>{const q=typeof raw==="string"?H.pin(raw):H.identity(raw);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
 const sourcePin={bytes:752143,sha256:"c5dfd4ebc3f9af51bc448cea524cd37a59d5eab15067b78c7accd737364b8771",git_blob:"ce469d19b235a66dd1316e90fd2c938301635a2d"};
 ok(ip(SOURCEraw,sourcePin),"selected-complete-SOURCE");
 const S=JSON.parse(SOURCEraw),I=JSON.parse(INDEXraw),D=JSON.parse(HANDOFFraw);
 ok(same(I.source,sourcePin)&&same(D.source,sourcePin),"index-handoff-SOURCE-binding");
 ok(ip(INDEXraw,D.index),"handoff-complete-INDEX-binding");
 ok(S.record_count===35&&S.records.length===35,"exact35-records");
 ok(Object.keys(F).sort().join("\n")===S.records.map(r=>r.role).sort().join("\n"),"exact-complete-record-domain");
 const observed=[];
 for(let n=0;n<S.records.length;n++){
  const r=S.records[n],i=I.required_records[n];
  ok(same({role:r.role,identity:r.identity,delivery:r.delivery},i),"ordered-index-row:"+r.role);
  ok(typeof F[r.role]==="string"&&ip(F[r.role],r.identity),"independent-whole-record:"+r.role);
  if(r.delivery==="inline")ok(F[r.role]===r.complete_utf8,"exact-inline:"+r.role);
  else ok(r.delivery==="external"&&same(I.required_external_by_exact_role[r.role],r.identity),"exact-external:"+r.role);
  observed.push({role:r.role,identity:r.identity,delivery:r.delivery});
 }
 ok(S.records.filter(r=>r.delivery==="inline").length===31&&Object.keys(I.required_external_by_exact_role).length===4,"31-inline4-external");
 const C=JSON.parse(F["bundle/configuration.json"]),K=JSON.parse(F["controller/Root-controls.template.json"]),contract=JSON.parse(F["contract.json"]);
 ok(same(C.limits,contract.limits),"literal-contract-limits");
 ok(C.saved_target.artifact_id===18267793657&&C.saved_target.archive.bytes===283749697&&C.saved_target.archive.sha256==="50ba4f47a6d468f5c024b6effedbaeda754532a475fee9184defd99ede649fd2","exact-unconsumed-saved-target");
 ok(C.consumed_original.artifact_id===18266275085&&C.consumed_original.archive.bytes===202928195&&C.consumed_original.archive.sha256==="2944151015e4a8565668229ea3180eaf4b7d2f9eb2990f5a03adde2aa45afb9d","exact-consumed-original");
 ok(same(contract.saved_target,C.saved_target)&&same(contract.consumed_original,C.consumed_original),"contract-target-identities");
 ok(Object.values(S.actual).every(v=>v===null)&&Object.values(contract.actual).every(v=>v===null),"no-current-runtime-authority-or-acceptance");
 ok(K.status==="INERT_SOURCE_TEMPLATE"&&["source","Root_source_adoption","Root_input_admission","independent_review","authority","current_DATA","candidate","canonical_gate_acceptance","native_acceptance"].every(k=>K[k]===null),"inert-Root-template");
 const old=JSON.parse(F["history/failed-recovery-SOURCE.json"]),O=Object.fromEntries(old.records.filter(r=>typeof r.complete_utf8==="string").map(r=>[r.role,r.complete_utf8]));
 for(const n of ["relay.py","test_relay.py"])ok(F["bundle/"+n]===O[n],"literal-inherited:"+n);
 ok(F["bundle/relay-selection.json"]===O["selection.json"],"literal-relay-case-selection");
 for(const [name,p]of Object.entries({...C.programs,...C.records}))ok(ip(F["bundle/"+name],p),"current-dependency:"+name);
 const inherited=JSON.parse(O["limits.json"]);
 ok(inherited.report_bytes===1572864,"exact-inherited-report-bound");
 const body=F["bundle/recover_saved.py"],tests=F["bundle/test_saved.py"];
 const used=[...body.matchAll(/(?<![\w.])LIMITS\["([^"]+)"\]/g)].map(x=>x[1]);
 ok(used.every(k=>Object.prototype.hasOwnProperty.call(C.limits,k)),"all-direct-limit-keys-exist");
 ok(body.includes('R.LIMITS["report_bytes"]')&&!body.includes(', LIMITS["report_bytes"]'),"provisional-report-key-defect-closed");
 ok(!body.includes('self.git("published-base-tree", ["cat-file", "tree"')&&!body.includes('self.git("custody-root-object", ["cat-file", "tree"'),"both-binary-tree-stdout-sites-removed");
 ok(body.includes('stdout=stream')&&body.includes('resource.setrlimit(resource.RLIMIT_FSIZE, (value, value))')&&body.includes('COMPLETE_RAW_TREE_IDENTITY'),"bounded-byte-safe-private-tree-adapter");
 ok(body.includes('LOCAL_ADVERTISED_TREE_HASH')&&body.includes('CUSTODY_ROOT_OBJECT_HASH'),"both-parent-tree-identities-retained");
 ok((tests.match(/^    def test_/gm)||[]).length===14,"current14-owned-methods");
 ok(tests.includes('M.phase_join("22-post14d-integration", root, success_rows, True)')&&tests.includes('bytes(range(255, 235, -1))'),"positive-phase-and-binary-fixtures");
 const manifest=JSON.parse(F["bundle/failed-manifest.json"]),receipt=JSON.parse(F["bundle/failed-receipt.json"]);
 ok(manifest.complete===false&&receipt.complete===false&&manifest.candidate===null,"failed-original-transport-status-preserved");
 ok(manifest.publication.length===24&&manifest.publication.slice(0,23).every(x=>x.acknowledged===true)&&manifest.publication[23].acknowledged===false&&manifest.publication[23].outcome==="REQUEST_OUTCOME_UNKNOWN","23-acks-and24th-unknown-literal");
 ok(same(manifest.original_integration_outputs.outputs,C.output_pins)&&Object.keys(C.output_pins).length===8,"all-eight-output-identities");
 ok(manifest.original_integration_outputs.original_wrapper_outcome==="FAILED","helper-success-distinct-from-wrapper");
 ok(manifest.original_snapshot.complete_file_count===412&&manifest.diagnostics.length===45,"412-file-snapshot45-diagnostics");
 const outputBytes=Object.values(C.output_pins).reduce((n,p)=>n+p.bytes,0);
 ok(outputBytes===172813397&&Object.values(C.output_pins).every(p=>p.bytes<=C.limits.custody_blob_bytes),"exact-total-output-bytes-and-individual-fit");
 const correspondence=JSON.parse(F["evidence/whole-correspondence.json"]);
 const bindings={
  renderer:[O["render.js"],F["controller/render.js"]],
  selection:[O["selection.json"],F["controller/Root-controls.template.json"]],
  workflow:[O["workflow.yml"],F["controller/workflow.yml"]],
  orchestration:[O["relay.py"],F["bundle/recover_saved.py"]],
  "report-bound-helper":[F["history/before-report-bound-helper.py"],F["history/before-raw-tree-helper.py"]],
  "positive-phase-fixture":[F["history/before-report-bound-tests.py"],F["history/before-raw-tree-tests.py"]],
  "raw-tree-file-boundary":[F["history/before-raw-tree-helper.py"],F["bundle/recover_saved.py"]],
  "binary-tree-fixture":[F["history/before-raw-tree-tests.py"],F["bundle/test_saved.py"]]
 };
 const equalBytes=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const splice=(a,o,n,b)=>{const out=new Uint8Array(a.length-n+b.length);out.set(a.subarray(0,o));out.set(b,o);out.set(a.subarray(o+n),o+b.length);return out;};
 ok(correspondence.pairs.length===8,"all-eight-provider-bound-pairs");
 for(const p of correspondence.pairs){
  ok(same([p.before.complete_utf8,p.after.complete_utf8],bindings[p.label]),"actual-provider-bodies:"+p.label);
  const a=H.utf8(p.before.complete_utf8),b=H.utf8(p.after.complete_utf8);
  ok(ip(a,p.before.identity)&&ip(b,p.after.identity),"whole-pair-identities:"+p.label);
  let f=a,g=b;
  for(const v of [...p.spans].reverse()){
   ok(Number.isInteger(v.offset)&&v.offset>=0&&v.offset+v.before_bytes<=a.length&&v.offset+v.after_bytes<=b.length,"span-bounds:"+p.label);
   const before=a.slice(v.offset,v.offset+v.before_bytes),after=b.slice(v.offset,v.offset+v.after_bytes);
   ok(ip(before,v.before_slice_identity)&&ip(after,v.after_slice_identity),"whole-span-identities:"+p.label);
   f=splice(f,v.offset,v.before_bytes,after);g=splice(g,v.offset,v.after_bytes,before);
  }
  ok(equalBytes(f,b)&&equalBytes(g,a),"byte-complete-forward-inverse:"+p.label);
 }
 ok(P.length===2,"two-independent-narrow-comparisons");
 for(const p of P){
  const before=F[p.name==="recover_saved.py"?"history/first-review-helper.py":"history/before-report-bound-tests.py"],after=F["bundle/"+p.name];
  ok(ip(before,p.before)&&ip(after,p.after),"narrow-whole-identities:"+p.name);
  for(const reverse of [false,true]){
   const a=(reverse?after:before).split("\n");
   for(const h of [...p.hunks].reverse()){
    const at=(reverse?h.after_line:h.before_line)-1,removed=reverse?h.after:h.before,added=reverse?h.before:h.after;
    ok(same(a.slice(at,at+removed.length),removed),"narrow-exact-span:"+p.name+":"+at+":"+reverse);
    a.splice(at,removed.length,...added);
   }
   ok(a.join("\n")===(reverse?before:after),"narrow-complete-restoration:"+p.name+":"+reverse);
  }
 }
 const workflow=F["controller/workflow.yml"];
 const fragments=[...workflow.matchAll(/^          P196_PART_(\d+): "([A-Za-z0-9+/=]+)"$/gm)].map(x=>({index:Number(x[1]),text:x[2]}));
 const declared=Number(workflow.match(/^          P196_PART_COUNT: "(\d+)"$/m)[1]);
 ok(fragments.length===declared&&declared<=64&&fragments.every((x,i)=>x.index===i&&x.text.length<=10000),"complete-ordered-wire-fragments");
 const encoded=fragments.map(x=>x.text).join(""),alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const bytes=[];let bits=0,value=0;
 for(const c of encoded){if(c==="=")break;const n=alphabet.indexOf(c);if(n<0)throw Error("base64");value=(value<<6)|n;bits+=6;if(bits>=8){bits-=8;bytes.push((value>>bits)&255);}}
 const payload=Uint8Array.from(bytes),text=decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));
 ok(payload.length===Number(workflow.match(/^          P196_PAYLOAD_BYTES: "(\d+)"$/m)[1])&&H.sha256(payload)===workflow.match(/^          P196_PAYLOAD_SHA256: "([a-f0-9]{64})"$/m)[1],"independent-whole-wire-payload");
 const wire=JSON.parse(text);
 ok(wire.schema==="p196.saved-recovery.materialization.v1"&&wire.records.length===12,"exact-twelve-wire-files");
 const expectedNames=Object.keys(F).filter(x=>x.startsWith("bundle/")).map(x=>x.slice(7)).sort().concat(["Root-controls.json"]);
 ok(same(wire.records.map(x=>x.path),expectedNames),"complete-wire-path-domain");
 for(const r of wire.records){
  const expected=r.path==="Root-controls.json"?F["controller/Root-controls.template.json"]:F["bundle/"+r.path];
  ok(r.complete_utf8===expected&&ip(r.complete_utf8,r.identity),"independent-wire-body:"+r.path);
 }
 ok(workflow.includes("      false &&")&&workflow.includes("github.run_attempt == 1"),"workflow-inert-first-attempt");
 ok(workflow.includes("if: always() && steps.admission.outputs.complete == 'true'")&&workflow.includes("if: always() && steps.admission.outputs.diagnostic == 'true'"),"separate-complete-upload-and-diagnostic-gates");
 return {schema:"p196.independent-saved-custody.SOURCE-check.v1",status:"PASS_SOURCE_REPRESENTATION_AND_EXACT_CORRECTIONS",source:sourcePin,conditions:checks.length,checks,complete_records:observed,provider_bound_pairs:8,reviewer_narrow_pairs:2,reviewer_narrow_hunks:P.reduce((n,p)=>n+p.hunks.length,0),independently_decoded_wire_files:12,exact_raw_output_bytes:outputBytes,Python:null,artifact_acquisition:null,custody_push:null,DATA:null,native_acceptance:null};
};