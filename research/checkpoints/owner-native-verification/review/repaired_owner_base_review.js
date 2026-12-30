function reviewNewOwner(d,H){
 const {carrier,baseline,source,audit,sourcePeer,originalGuard,addon,admission}=d,checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const get=path=>{const f=carrier.files.find(x=>x.path===path);if(!f)throw Error("missing "+path);return f.content;};
 for(const f of carrier.files)C("Exact immutable carrier "+f.path,eq(fp(f.content),f.pin));
 const runner=get("HOSTED_RUNNER.py"),workflow=get("HOSTED_WORKFLOW.yml.txt"),templateText=get("ACTIVATION.TEMPLATE.json"),t=JSON.parse(templateText),manifest=JSON.parse(get("CLOSED_ACCEPTED_OBJECT_MANIFEST.json")),delta=JSON.parse(get("EXACT_CURRENT_DELTA.json")),installation=JSON.parse(get("INSTALLATION.json")),closure=JSON.parse(get("MINIMAL_CLOSURE.json")),identityPath=(delta.metadata_documents.find(x=>x.path.startsWith("ACCEPTED_OBJECT_IDENTITIES"))?.path??carrier.files.find(x=>x.path.startsWith("ACCEPTED_OBJECT_IDENTITIES")).path),ids=JSON.parse(get(identityPath));
 function changes(body,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.new_text:g.old_text,to=reverse?g.old_text:g.new_text;C((reverse?"Inverse ":"Forward ")+g.label,body.split(from).length-1===g.occurrences);body=body.split(from).join(to);}return body;}
 for(const [kind,path,groups] of [["runner","HOSTED_RUNNER.py",delta.runner_groups],["workflow","HOSTED_WORKFLOW.yml.txt",delta.workflow_groups]]){
  C(kind+" baseline binding",eq(fp(baseline[kind]),delta.baseline_files[kind]));
  C(kind+" current binding",eq(fp(get(path)),delta.current_files[kind]));
  C(kind+" complete exact forward delta",changes(baseline[kind],groups,false)===get(path));
  C(kind+" complete exact inverse delta",changes(get(path),groups,true)===baseline[kind]);
 }
 function patch(text,operations,orders){
  let root=JSON.parse(text);const keys=p=>p===""?[]:p.slice(1).split("/").map(k=>k.replaceAll("~1","/").replaceAll("~0","~")),at=p=>p.reduce((v,k)=>v[k],root);
  for(const o of operations){const p=keys(o.path);if(!p.length)throw Error("Unreviewed root replacement");const parent=at(p.slice(0,-1)),key=p.at(-1);if(o.op!=="add"&&!Object.hasOwn(parent,key))throw Error("Missing metadata preimage "+o.path);if(o.op==="remove"){if(Array.isArray(parent))parent.splice(Number(key),1);else delete parent[key];}else if(o.op==="replace")parent[key]=JSON.parse(JSON.stringify(o.value));else if(o.op==="add"){if(Array.isArray(parent))parent.splice(key==="-"?parent.length:Number(key),0,JSON.parse(JSON.stringify(o.value)));else{if(Object.hasOwn(parent,key))throw Error("Existing add preimage");parent[key]=JSON.parse(JSON.stringify(o.value));}}else throw Error("Unknown metadata operation");}
  for(const o of orders){const p=keys(o.path),v=at(p);if(!eq(Object.keys(v).sort(),[...o.keys].sort()))throw Error("Metadata key set");const next=Object.fromEntries(o.keys.map(k=>[k,v[k]]));if(!p.length)root=next;else at(p.slice(0,-1))[p.at(-1)]=next;}
  return JSON.stringify(root,null,2)+"\n";
 }
 for(const md of delta.metadata_documents){
  const key=md.path.startsWith("ACTIVATION")?"template":md.path.startsWith("CLOSED")?"manifest":md.path==="MINIMAL_CLOSURE.json"?"closure":"identities",before=baseline[key],now=get(md.path);
  C(md.path+" baseline pin",eq(fp(before),md.baseline_pin));C(md.path+" current pin",eq(fp(now),md.current_pin));
  C(md.path+" exact forward metadata",patch(before,md.forward,md.forward_orders)===now);
  C(md.path+" exact inverse metadata",patch(now,md.inverse,md.inverse_orders)===before);
 }
 const guard=get("OWNER_AUTHORITY_GUARD.py"),oldWF=".github/workflows/p196-owner-zero-nine-low100-six-exit-exclusion.yml";
 C("Exact independently reviewed authority guard with path substitution only",originalGuard.split(oldWF).join(installation.workflow_path)===guard&&runner.split(guard).length===2);
 const targets=JSON.parse(runner.match(/^TARGETS = (.+)$/m)[1].replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null")),s=targets[0];
 C("Exactly one new current source",targets.length===1&&eq(s,installation.target_inventory)&&eq(t.target_order,[s.module])&&t.maximum_new_targets===1);
 for(const [kind,body,pinKey,gitKey] of [["source",source,"source_pin","source_git_sha1"],["audit",audit,"audit_pin","audit_git_sha1"]]){const f=fp(body);C(kind+" original frozen bytes bound",eq(s[pinKey],[f.bytes,f.sha256])&&s[gitKey]===f.git_blob_sha1);C(kind+" exact ordered query commands",eq([...body.matchAll(/^#(?:check|print axioms) .+$/gm)].map(x=>x[0]),s[kind+"_commands"]));}
 C("Source review independently authored and current",fp(sourcePeer).git_blob_sha1===s.source_review_blob&&eq(fp(sourcePeer),t.current_source_authority.source_peer));
 C("No operative authority fabricated",t.enabled===false&&t.activation_id===null&&t.approved_preparation_commit===null&&t.current_control_review_pin===null&&t.owner_authorization===null&&t.legacy_preflight===null&&t.operative_ledger===null&&t.source_consumption_record===null&&!("task"in t));
 C("Permanent source-keyed claim and activation paths",t.claim_path==="research/checkpoints/owner-native-verification/claims/"+s.source_pin[1]+".json"&&t.activation_path===installation.packet_root+"/activations/"+s.source_pin[1]+".json");
 C("Fixed actual workflow identity and trigger",t.workflow_path===installation.workflow_path&&workflow.includes('workflow=fetch("'+installation.workflow_path+'",100000)')&&workflow.includes(t.activation_path));
 C("Serialized noncanceling owner route and empty permissions",workflow.includes("group: p196-owner-native-verification-v1")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("permissions: {}"));
 C("Exact runner and workflow pins",workflow.split(fp(runner).sha256).length===3&&t.approved_runner_sha256===fp(runner).sha256&&t.approved_workflow_sha256===fp(workflow).sha256);
 C("Unchanged limits and mandatory three native gates",eq(t.limits,JSON.parse(baseline.template).limits)&&t.runner_budget_seconds===750&&["compile","default_replay","full_literal_audit"].every(k=>runner.includes('"'+k+'"'))&&runner.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}'));
 C("No live Serotine identity substitution",!runner.includes('activation["task"]')&&!runner.includes('approved_task_id"]'));
 const expected=installation.expected_counts;
 C("Exact complete provider totals",manifest.complete===true&&manifest.unresolved.length===0&&manifest.objects.length===expected.providers&&manifest.objects.reduce((n,x)=>n+x.parts.length,0)===expected.parts&&manifest.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===expected.decoded_bytes&&ids.objects.length===expected.historical_identities);
 C("Manifest and identity pins agree with template",eq(t.closed_manifest_pin,[fp(get("CLOSED_ACCEPTED_OBJECT_MANIFEST.json")).bytes,fp(get("CLOSED_ACCEPTED_OBJECT_MANIFEST.json")).sha256])&&t.physical_custody_sha256===fp(get(identityPath)).sha256);
 const baseManifest=JSON.parse(baseline.manifest),baseIds=JSON.parse(baseline.identities),extra=addon?[addon.carrier]:[],pool=[...baseManifest.objects,...extra];
 C("Every selected accepted carrier unchanged",manifest.objects.every(row=>pool.some(x=>eq(row,x))));
 C("Original historical identities unchanged",ids.objects.slice(0,baseIds.objects.length).every((x,i)=>eq(x,baseIds.objects[i])));
 C("Only actually admitted new provider identity",addon?ids.objects.length===baseIds.objects.length+1&&eq(ids.objects.at(-1),addon.identity)&&fp(d.admissionText).git_blob_sha1===addon.identity.root_admission.git_blob_sha1&&admission.module===addon.identity.module:ids.objects.length===baseIds.objects.length&&get(identityPath)===baseline.identities);
 const visited=new Set(),active=new Set(),external=new Set();function visit(x){if(x==="Std"||x.startsWith("Lean.")||x==="Init"){external.add(x);return;}if(visited.has(x))return;if(active.has(x))throw Error("Provider cycle");if(!Object.hasOwn(manifest.accepted_imports,x))throw Error("Unresolved provider "+x);active.add(x);for(const y of manifest.accepted_imports[x])visit(y);active.delete(x);visited.add(x);}
 for(const x of s.source_imports)visit(x);
 C("Exact minimal reachable provider closure",eq([...visited].sort(),manifest.objects.map(x=>x.module).sort())&&eq([...visited].sort(),[...closure.selected_providers].sort()));
 C("No new target smuggled as provider",!visited.has(s.module)&&manifest.activation_enabled===false&&closure.current_target_admission===null);
 C("No provider acquisition or execution in control review",closure.provider_payload_acquisition===0&&closure.provider_decode===0&&closure.provider_compile===0&&closure.provider_replay===0);
 C("All physical preparation paths have current immutable pins",installation.files.every(f=>{const own=carrier.files.find(x=>installation.packet_root+"/"+x.path===f.path);return own?eq(own.pin,f.pin):true;}));
 return{schema:"p196-independent-current-new-owner-control-review-v1",status:"PASS_GENUINE_INDEPENDENT_CURRENT_OWNER_ADAPTER_REVIEW",checks,targets,counts:{current_comparisons:checks.length,failed:0,runner_groups:delta.runner_groups.length,workflow_groups:delta.workflow_groups.length,metadata_operations:delta.metadata_documents.reduce((n,x)=>n+x.forward.length,0),metadata_orders:delta.metadata_documents.reduce((n,x)=>n+x.forward_orders.length,0),providers:visited.size,parts:expected.parts,object_bytes:expected.decoded_bytes,historical_identities:ids.objects.length},native_started:0,old_suites_repeated:0,source_mathematics_suites_repeated:0};
}
