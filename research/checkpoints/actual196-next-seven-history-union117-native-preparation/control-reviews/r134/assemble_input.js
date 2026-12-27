function assembleNative117Review(M,P,T,H){
 const G={},hashes=new Map();
 const hash=s=>{if(!hashes.has(s))hashes.set(s,H(s));return hashes.get(s);};
 for(const r of P.files){
  const s=T[r.identity];if(typeof s!=="string")throw Error("Missing exact ordinary input "+r.identity);
  const h=hash(s);if(["bytes","sha256","git_blob"].some(k=>h[k]!==r[k]))throw Error("Exact input pin "+r.identity);
  for(const {group,key}of r.roles){G[group]??={};if(G[group][key]!==undefined&&G[group][key]!==s)throw Error("Duplicate input role");G[group][key]=s;}
 }
 const clone=x=>JSON.parse(JSON.stringify(x)),m=clone(M);
 function patchTree(before,p){
  const map=new Map(before.tree.map(e=>[e.path,e]));
  for(const c of p.changes){if(JSON.stringify(map.get(c.path)??null)!==JSON.stringify(c.before))throw Error("Actual tree delta preimage "+c.path);if(c.after===null)map.delete(c.path);else map.set(c.path,c.after);}
  if(p.order.length!==map.size||new Set(p.order).size!==map.size)throw Error("Tree metadata order");
  return {...p.metadata,tree:p.order.map(path=>{if(!map.has(path))throw Error("Tree path");return map.get(path);})};
 }
 const R={...m.restoration,files:G.restoration_files};
 const im=JSON.parse(R.files["restoration_assembly/INPUT_MANIFEST.json"]);
 const joined=im.parts.map(p=>{const s=R.files["restoration_assembly/"+p.path],h=hash(s);if(["bytes","sha256","git_blob"].some(k=>h[k]!==p[k]))throw Error("Restoration part");return s;}).join("");
 if(["bytes","sha256","git_blob"].some(k=>hash(joined)[k]!==im.input_pin[k]))throw Error("Complete restoration input");
 R.construction=JSON.parse(joined);R.validator=R.files["validate_received_originals.py"];
 R.delta=JSON.parse(R.files["restoration_assembly/CONTROL_DELTA.json"]);
 R.manifest=JSON.parse(R.files["restoration_assembly/CURRENT_FILE_MANIFEST.json"]);
 R.actual_baseline=R.delta.baseline.text;R.actual_descriptor=R.files["restoration_assembly/VERIFIED_ORIGINALS.json"];
 const D={...m.data,files:G.data_files,baseline_adapter:G.baseline_adapter.baseline_adapter};
 const runtime={...m.runtime,files:G.runtime_files,baseline:{...m.runtime.baseline,...G.runtime_baseline}};
 runtime.tree=patchTree(D.tree,m.runtime.tree.patch);runtime.data_tree=D.tree;runtime.baseline.tree=D.baseline_tree;
 const binding={...m.binding,binding_tree:patchTree(runtime.tree,m.binding.binding_tree.patch),
  before_contract:runtime.files["CONTROL_REVIEW_CONTRACT.json"],after_contract:G.current_bound_files["CONTROL_REVIEW_CONTRACT.json"],
  before_readiness:runtime.files["READINESS.json"],after_readiness:G.current_bound_files["READINESS.json"],
  bound_manifest:JSON.parse(G.current_bound_files["runtime_assembly/CURRENT_BOUND_FILE_MANIFEST.json"])};
 binding.receipt={...binding.receipt,body:G.author_final_receipt.receipt,obj:JSON.parse(G.author_final_receipt.receipt)};
 return {restoration:R,data:D,runtime,binding,groups:G,root:{...m.root,report:JSON.parse(G.root_control.report)}};
}
