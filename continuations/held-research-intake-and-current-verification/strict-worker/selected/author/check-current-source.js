return function(input,H) {
 const checks=[];function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name)}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
 function eq(a,b){if(a.length!==b.length)return false;for(let i=0;i<a.length;i++)if(a[i]!==b[i])return false;return true}
 function concat(parts){const n=parts.reduce((s,x)=>s+x.length,0),out=new Uint8Array(n);let at=0;for(const p of parts){out.set(p,at);at+=p.length}return out}
 function triple(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}}
 let pairs=0,forward=0,inverse=0;
 for(const part of input.correspondence_parts){ck("whole correspondence part "+part.identity.git_blob,same(H.pin(part.raw),part.identity));const doc=JSON.parse(part.raw);
 for(const p of doc.pairs){pairs++;const original=H.utf8(p.before_complete_utf8),final=H.utf8(p.after_complete_utf8),images={before:original,after:final};
  ck(p.path+" original whole identity",same(H.identity(original),p.before));ck(p.path+" final whole identity",same(H.identity(final),p.after));
  function fragment(v){if(typeof v==="string")return H.utf8(v);ck(p.path+" bounded range",Object.hasOwn(images,v.source)&&Number.isInteger(v.offset_bytes)&&Number.isInteger(v.bytes)&&v.offset_bytes>=0&&v.bytes>=0&&v.offset_bytes+v.bytes<=images[v.source].length);return images[v.source].slice(v.offset_bytes,v.offset_bytes+v.bytes)}
  for(const [direction,changes,start,end]of [["forward",p.forward,original,final],["inverse",p.inverse,final,original]]){let state=start;for(let i=0;i<changes.length;i++){const e=changes[i],before=fragment(e.before),after=fragment(e.after);ck(p.path+" "+direction+" preimage "+i,eq(state.slice(e.offset_bytes,e.offset_bytes+before.length),before));state=concat([state.slice(0,e.offset_bytes),after,state.slice(e.offset_bytes+before.length)]);if(direction==="forward")forward++;else inverse++}ck(p.path+" whole "+direction,eq(state,end))}
 }}
 ck("16 complete pairs",pairs===16);ck("93 forward and inverse spans",forward===93&&inverse===93);
 const current=input.current,old=input.predecessor;
 for(const [path,body] of Object.entries(current))ck("current complete body "+path,same(H.pin(body.raw),body.identity));
 const manifest=JSON.parse(current["worker/source-manifest.json"].raw),packet=JSON.parse(current["worker/worker-packet.json"].raw);
 ck("worker14 plus manifest",Object.keys(manifest.files).length===14&&packet.records.length===15);
 for(const [path,pin]of Object.entries(manifest.files))ck("worker manifest leaf "+path,same(triple(pin),current["worker/"+path].identity)&&pin.filesystem_mode===420);
 for(const record of packet.records){const selected=current["worker/"+record.path];ck("whole worker packet record "+record.path,selected&&record.complete_utf8===selected.raw&&same(triple(record),selected.identity))}
 ck("worker packet manifest",same(packet.source_manifest,current["worker/source-manifest.json"].identity));
 const outer=JSON.parse(current["outer/source-manifest.json"].raw),contract=JSON.parse(current["outer/runtime-contract.json"].raw),recipe=JSON.parse(current["outer/templates/instantiation.recipe.json"].raw);
 ck("outer14 files",Object.keys(outer.files).length===14);
 for(const [path,pin]of Object.entries(outer.files))ck("outer manifest leaf "+path,same(triple(pin),current["outer/"+path].identity)&&pin.filesystem_mode===420);
 ck("outer worker packet",same(outer.current_complete_worker_packet,current["worker/worker-packet.json"].identity));
 ck("outer worker manifest",same(outer.current_worker_manifest,current["worker/source-manifest.json"].identity));
 ck("recipe contract",same(recipe.contract,current["outer/runtime-contract.json"].identity));
 ck("recipe worker manifest",same(recipe.known_worker.manifest,current["worker/source-manifest.json"].identity));
 ck("recipe worker packet",same(recipe.known_worker.packet,current["worker/worker-packet.json"].identity));
 const bp=current["outer/controls/account-and-render.bootstrap.template.py"],wf=current["outer/.github/workflows/union-accounting.template.yml"],au=current["outer/evidence/embedded-workflow-authenticator.py"];
 ck("bootstrap strict packet",bp.raw.includes("WORKER_PACKET = "+JSON.stringify(current["worker/worker-packet.json"].identity)));
 ck("bootstrap strict manifest",bp.raw.includes("WORKER_MANIFEST = "+JSON.stringify(current["worker/source-manifest.json"].identity)));
 ck("workflow strict manifest",wf.raw.includes('literals["WORKER_MANIFEST"]["git_blob"] == "'+current["worker/source-manifest.json"].identity.git_blob+'"'));
 const begin=wf.raw.indexOf("          import ast, hashlib"),end=wf.raw.indexOf("\n          PY",begin),extract=wf.raw.slice(begin,end).split("\n").map(x=>x.startsWith("          ")?x.slice(10):x).join("\n")+"\n";
 ck("complete exact authenticator",extract===au.raw);
 for(const name of ["CANDIDATE","DATA_PIN","ASSEMBLY_FENCE","TRANSPORT_FENCE","WORKER_REVIEW"])ck("unbound runtime field "+name,bp.raw.includes(name+" = None"));
 ck("current sidecar context untouched",bp.raw.includes("SIDECAR_CONTEXT_PIN = "+JSON.stringify(input.sidecar_context.identity)));
 for(const [i,path]of [[0,".github/workflows/union-accounting.template.yml"],[1,"controls/account-and-render.bootstrap.template.py"]])ck("current hosted template "+path,same(contract.hosted_controls.exactly_three_files[i].template,current["outer/"+path].identity));
 ck("current recipe bootstrap",same(recipe.known_template.bootstrap,bp.identity));ck("current recipe workflow",same(recipe.known_template.workflow,wf.identity));
 ck("all resource bounds literal",same(contract.resource_bounds,JSON.parse(old["outer/runtime-contract.json"].raw).resource_bounds));
 ck("all budget fields literal",same(contract.budget,JSON.parse(old["outer/runtime-contract.json"].raw).budget));
 ck("all worker budgets literal",same(JSON.parse(current["worker/runtime-contract.json"].raw).budgets,JSON.parse(old["worker/runtime-contract.json"].raw).budgets));
 ck("all output scope literal",same(contract.exact_outputs,JSON.parse(old["outer/runtime-contract.json"].raw).exact_outputs));
 function regions(raw,re){const m=[...raw.matchAll(re)],out={};for(let i=0;i<m.length;i++)out[m[i][1]]=raw.slice(m[i].index,i+1<m.length?m[i+1].index:raw.length);return out}
 let methods=0;
 for(const path of ["tests/test_preparation_mode.py","tests/test_context_fetch.py"]){const after=current["outer/"+path],before=old["outer/"+path],a=regions(before.raw,/^    def (test_[A-Za-z0-9_]+)\(/gm),b=regions(after.raw,/^    def (test_[A-Za-z0-9_]+)\(/gm);ck(path+" nine exact method names",Object.keys(a).length===9&&same(Object.keys(a),Object.keys(b)));for(const name of Object.keys(a)){ck(path+" literal method "+name,a[name]===b[name]);methods++}ck(path+" current bootstrap guard",after.raw.includes(bp.identity.sha256));ck(path+" current workflow guard",after.raw.includes(wf.identity.sha256));ck(path+" current manifest tuple",after.raw.includes("WORKER="+JSON.stringify(current["worker/source-manifest.json"].identity)));}
 ck("18 outer method bodies literal",methods===18);
 const b0=regions(old["outer/controls/account-and-render.bootstrap.template.py"].raw,/^def ([A-Za-z0-9_]+)\(/gm),b1=regions(bp.raw,/^def ([A-Za-z0-9_]+)\(/gm);
 ck("all bootstrap names",same(Object.keys(b0),Object.keys(b1)));for(const name of Object.keys(b0))ck("bootstrap whole declaration literal "+name,b0[name]===b1[name]);
 ck("required20 plus16 unchanged names/count",recipe.required_tests.focused_methods===20&&recipe.required_tests.checkpoint_export_methods===16&&recipe.required_tests.actual_results===null);
 ck("canonical mutation none",input.canonical_mutations===0);
 ck("unchanged sidecar complete pin",same(H.pin(input.sidecar_context.raw),input.sidecar_context.identity));
 return {schema:"p196.strict-two-archival-owner.complete-static-author-checks.v1",status:"PASS",check_count:checks.length,checks,complete_pairs:pairs,forward_spans:forward,inverse_spans:inverse,actual_Python:null,actual_worker:null,final_INPUT:null,qualification:"Exact source identities, finite inverses and transitive current joins only. Actual isolated Python and final execution remain separate mandatory gates."};
};