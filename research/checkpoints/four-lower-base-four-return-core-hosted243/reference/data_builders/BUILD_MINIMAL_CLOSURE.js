return function(H,B,C,closed48,donors) {
"use strict";
const j=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x));
const baselineManifest=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),baselineIdentity=JSON.parse(B["ACCEPTED_OBJECT_IDENTITIES_53.json"]);
const imports={...closed48.accepted_imports,...baselineManifest.accepted_imports},available=new Map([...closed48.objects,...baselineManifest.objects].map(r=>[r.module,r]));
for(const d of Object.values(donors)){imports[d.module]=d.imports;available.set(d.module,d.carrier);}
const direct=C.source.raw.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
const seen=new Set(),active=new Set(),dfs=[];function visit(m){if(m==="Std"||seen.has(m))return;if(active.has(m)||!imports[m]||!available.has(m))throw Error("missing or cyclic provider "+m);active.add(m);for(const dep of imports[m])visit(dep);active.delete(m);seen.add(m);dfs.push(m);}for(const m of direct)visit(m);
const baseOrder=JSON.parse(B["SOURCE_IMPORT_CLOSURE.json"]).topological_order;
const selected=[...baseOrder.filter(m=>seen.has(m)),...dfs.filter(m=>!baseOrder.includes(m))];
if(!selected.every((m,i)=>imports[m].every(d=>d==="Std"||selected.indexOf(d)>=0&&selected.indexOf(d)<i)))throw Error("topological order");
const identity=copy(baselineIdentity),existing=new Set(identity.objects.map(r=>r.module)),added=[];
for(const m of selected)if(!existing.has(m)){const d=donors[m];if(!d)throw Error("no actual new identity "+m);identity.objects.push(copy(d.identity));existing.add(m);added.push(d);}
identity.schema="p196-native"+C.id+"-accepted-"+identity.objects.length+"-object-identities-v1";
identity.original53_custody=H.fingerprint(B["ACCEPTED_OBJECT_IDENTITIES_53.json"]);identity.original53_records_unchanged=true;
identity.qualification="All original53 historical identity rows are exact. Only missing actually admitted provider identities are appended for source"+C.id+". Selected providers are separately bound by the minimal import graph; no fresh colocated cache or provider execution is claimed.";
const identityRaw=j(identity),identityPin=H.fingerprint(identityRaw),manifest=copy(baselineManifest);
manifest.target_order=[C.module];manifest.physical_custody_sha256=identityPin.sha256;
manifest.accepted_imports=Object.fromEntries(selected.map(m=>[m,imports[m]]));manifest.objects=selected.map(m=>copy(available.get(m)));
manifest.provenance.previous_closed37=H.fingerprint(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
manifest.provenance.additional_selected_original48_modules=selected.filter(m=>!baselineManifest.objects.some(r=>r.module===m)&&closed48.objects.some(r=>r.module===m));
manifest.provenance.actual_added_admissions=added.map(d=>d.join.admission);
manifest.qualification="Exact minimal accepted-provider closure for sole"+C.id+". Every retained carrier row is unchanged from its exact prior accepted manifest or actual original donor transport. No provider compilation/replay or current target admission is authorized.";
const parts=manifest.objects.reduce((n,r)=>n+r.parts.length,0),bytes=manifest.objects.reduce((n,r)=>n+r.expected_object.bytes,0);
const graph={schema:"p196-native"+C.id+"-exact-accepted-provider-closure-v1",source:C.source.pin,target:C.module,direct_imports:direct,accepted_imports:manifest.accepted_imports,topological_order:selected,selected_total:selected.length,historical_identity_count:identity.objects.length,encoded_parts:parts,total_object_bytes:bytes,all_selected_reachable:true,external_runtime_imports:["Std"],baseline37_manifest:H.fingerprint(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),baseline53_identity:H.fingerprint(B["ACCEPTED_OBJECT_IDENTITIES_53.json"]),additional_original48_modules:manifest.provenance.additional_selected_original48_modules,actual_added_suppliers:added.map(d=>d.join),provider_compile_replay:0,target_is_provider:false,qualification:"Exact source-import selection only. No sibling target or unnecessary accepted object is selected."};
return {identity,manifest,graph,identityPin,added_suppliers:added,files:{["ACCEPTED_OBJECT_IDENTITIES_"+identity.objects.length+".json"]:identityRaw,"CLOSED_ACCEPTED_OBJECT_MANIFEST.json":j(manifest),"SOURCE_IMPORT_CLOSURE.json":j(graph)},counts:{historical:identity.objects.length,selected:selected.length,carriers:selected.length,restored:selected.length,finalized:selected.length,authority:selected.length},parts,bytes};
};