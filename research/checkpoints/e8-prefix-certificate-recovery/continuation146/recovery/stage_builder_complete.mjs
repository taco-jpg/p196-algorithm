function(){
const inv=JSON.parse(JSON.stringify(load("Root146BaseInventory"))),E=new Map(inv.ordinary_entries.map(x=>[x.path,x])),cp=inv.checkpoint;
function add(path,x,group){const p=x.pin||x,e={path,git_blob:p.git_blob||p.sha,sha256:p.sha256,bytes:p.bytes,type:"blob",mode:"100644",group};if(E.has(path)&&E.get(path).git_blob!==e.git_blob)throw Error("collision "+path);if(!/^[a-f0-9]{40}$/.test(e.git_blob)||!Number.isInteger(e.bytes))throw Error("badpin "+path);E.set(path,e);}
const h=load("SixthActualPeerHandoff");for(const x of h.all_additions)add(x.path,x,"sixth_actual_peer");
const p=load("PrefixCollectorPeerManifest"),pbase="research/checkpoints/e8-prefix-clock-crop623-source01-first-collector01/independent-control-review";
for(const x of p.payloads)add(x.path,x,"prefix_collector_peer");
add(pbase+"/MANIFEST.json",load("PrefixCollectorPeerManifestPin"),"prefix_collector_peer");
add(pbase+"/CUSTODY.json",load("PrefixCollectorPeerCustodyPin"),"prefix_collector_peer");
add(cp+"/SIXTH03_NATIVE_ROOT_ACCEPTANCE.json",load("SixthNativeRootAcceptancePin"),"root_acceptance");
add(cp+"/PREFIXCLOCK_COLLECTOR_ROOT_APPROVAL.json",load("PrefixCollectorApprovalPin"),"root_approval");
add(cp+"/evidence/SixthActualPeerHandoff.json",load("SixthActualPeerHandoffPin"),"peer_handoff");
add(cp+"/recovery/stage_builder_complete.mjs",load("Root146StageCompleteBuilderPin"),"recovery");
add(cp+"/recovery/BASE_STAGE_INVENTORY.json",load("Root146BaseInventoryPin"),"recovery");add(cp+"/recovery/BASE_BINDINGS.json",load("Root146RecoveryBindingsPin"),"recovery");
inv.ordinary_entries=[...E.values()].sort((a,b)=>a.path.localeCompare(b.path));inv.groups.push({key:"SixthActualPeerManifest",primary_count:58,manifest:load("SixthActualPeerManifestPin"),custody:load("SixthActualPeerCustodyPin")},{key:"PrefixCollectorPeerManifest",primary_count:9,manifest:load("PrefixCollectorPeerManifestPin"),custody:load("PrefixCollectorPeerCustodyPin")});inv.base_stage_inventory=load("Root146BaseInventoryPin");inv.schema="p196.e8.continuation146.physical-inventory.v2";inv.new_accepted_modules=1;inv.new_accepted_endpoints=1;inv.new_acceptance=load("SixthNativeRootAcceptancePin");return inv;
}
