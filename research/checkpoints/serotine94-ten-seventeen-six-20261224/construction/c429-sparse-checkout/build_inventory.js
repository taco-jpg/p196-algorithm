function buildExactSparseInventory(input) {
  const require=(ok,label)=>{if(!ok)throw Error(label);};
  const path=value=>{require(typeof value==="string"&&/^[A-Za-z0-9._/-]+$/.test(value)&&!value.startsWith("/")&&value.split("/").every(x=>x!==""&&x!=="."&&x!==".."),"Exact ordinary path");return value;};
  const pin=row=>{require(row&&typeof row==="object","Pin object");path(row.path);require(/^[0-9a-f]{40}$/.test(row.blob)&&Number.isSafeInteger(row.bytes)&&row.bytes>=0,"Git identity");if(row.sha256!==undefined)require(/^[0-9a-f]{64}$/.test(row.sha256),"SHA256");return row;};
  const inventoryPath=path(input.inventory_path);
  const manifestPath=path(input.manifest_path);
  const workflowPath=path(input.workflow_path);
  const evidence="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence";
  require(input.acceptance_snapshot.acceptance_prefix===evidence&&input.acceptance_snapshot.complete_recursive_tree===true&&input.acceptance_snapshot.truncated===false,"Complete acceptance tree");
  const files=input.manifest_files.map(pin);
  require(new Set(files.map(x=>x.path)).size===files.length&&!files.some(x=>x.path===inventoryPath),"Manifest inputs before self inventory");
  const acceptance=input.acceptance_snapshot.acceptance_files.map(pin);
  require(new Set(acceptance.map(x=>x.path)).size===acceptance.length,"Acceptance path uniqueness");
  require(acceptance.every(x=>x.path.startsWith(evidence+"/")&&/^acceptance.*\.json$/.test(x.path.split("/").at(-1))),"Acceptance prefix and basename");
  const archives=input.materialized_archive_inputs.map(pin);
  const admin=input.administrative_files.map(pin);
  const required=new Map();
  for(const row of [...files,...archives,...acceptance,...admin]) {
    const old=required.get(row.path);
    require(!old||(old.blob===row.blob&&old.bytes===row.bytes&&(!old.sha256||!row.sha256||old.sha256===row.sha256)),"Duplicate path identity");
    if(!old||row.sha256)required.set(row.path,row);
  }
  const runtimePaths=[...files.map(x=>x.path),inventoryPath].sort();
  const checkoutPaths=[...new Set([...required.keys(),inventoryPath,manifestPath,workflowPath])].sort();
  const data={
    schema:"P196_EXACT_SPARSE_CHECKOUT_INVENTORY_V1",
    snapshot:input.acceptance_snapshot.snapshot,
    acceptance_tree:input.acceptance_snapshot.evidence_tree,
    manifest_path:manifestPath,workflow_path:workflowPath,
    runtime_paths:runtimePaths,acceptance_prefix:evidence,
    acceptance_files:[...acceptance].sort((a,b)=>a.path.localeCompare(b.path,"en",{sensitivity:"variant"})),
    archive_inputs:archives,administrative_files:admin,checkout_paths:checkoutPaths,
    remote_only_carrier_inputs:input.remote_only_carrier_inputs||[],
    qualification:"Only exact listed paths are materialized. Every published acceptance file is required and checked against HEAD before the unchanged fresh acceptance scan. Original carriers unavailable in the published tree retain their existing explicit acquisition routes.",
    proof_processes:0,accepted_provider_rebuilds:0,accepted_provider_replays:0
  };
  data.acceptance_files.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  return {inventory:data,patterns:checkoutPaths.map(x=>"/"+x).join("\n")+"\n"};
}
