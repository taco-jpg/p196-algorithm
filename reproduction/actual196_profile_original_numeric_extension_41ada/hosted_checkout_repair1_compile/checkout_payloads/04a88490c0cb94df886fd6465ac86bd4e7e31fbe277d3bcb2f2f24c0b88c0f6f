/* Source metadata comparisons only. No Lean or imported module is executed. */
function verifyDepthRecursorRepair(input,sha256,utf8bytes){
  const checks=[],need=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
  const old=input.oldSource,source=input.source,oldFiles=input.oldFiles,files=input.files,d=input.derivation;
  const H=sha256,B=s=>utf8bytes(s).length,canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  need("Frozen immediate parent source",H(old)==="7ffc069990ae56b0995da1a4895f086454d63f17b4c3eaebd672fbe1aba8e2df");
  need("Exactly two compatibility edits",d.edits.length===2);
  let forward=old;for(const e of d.edits){need("Unique exact old token "+e.old,forward.split(e.old).length===2);need("Recorded offset "+e.old,forward.indexOf(e.old)===e.offset);forward=forward.replace(e.old,e.new);}
  need("Exact forward new source",forward===source);
  let inverse=source;for(const e of d.edits.slice().reverse()){need("Exact inverse span "+e.new,inverse.slice(e.offset,e.offset+e.new.length)===e.new);inverse=inverse.slice(0,e.offset)+e.old+inverse.slice(e.offset+e.new.length);}
  need("Exact full inverse source",inverse===old);
  const start=source.indexOf("private theorem minimum_length "),end=source.indexOf("\n/-- Unreachable cells",start);
  need("Both edits confined to private minimum_length",d.edits.every(e=>e.offset>=start&&e.offset<end));
  need("Pinned recursor spelling and case",source.includes("induction n using Nat.strongRecOn with\n    | ind n ih =>")&&!source.includes("Nat.strong_induction_on"));
  const endpointPlan=JSON.parse(files["endpoint_plan.json"]),oldPlan=JSON.parse(oldFiles["endpoint_plan.json"]);
  need("Exact eight qualified endpoint names",endpointPlan.endpoint_count===8&&canon(endpointPlan.endpoints)===canon(oldPlan.endpoints));
  function publicBlock(raw,name){const match=new RegExp("^theorem "+name+"(?:\\\\s|\\\\{)", "m");const needle="\ntheorem "+name;let p=raw.indexOf(needle);need("Endpoint found "+name,p>=0);const rest=raw.slice(p+1),lines=rest.split("\n");let end=lines.length;for(let i=1;i<lines.length;i++){if(/^(?:(?:private|noncomputable) )?(?:theorem|def|elab|end|#print)\b/.test(lines[i])){end=i;break;}}return lines.slice(0,end).join("\n");}
  for(const full of endpointPlan.endpoints){const n=full.split(".").pop();need("Public declaration and body byte-exact "+n,publicBlock(source,n)===publicBlock(old,n));}
  need("Exact imports",canon(source.split("\n").filter(l=>l.startsWith("import ")))===canon(old.split("\n").filter(l=>l.startsWith("import "))));
  need("Source hash/length in plan",endpointPlan.source_sha256===H(source)&&endpointPlan.source_bytes===B(source));
  const inventory=JSON.parse(files["import_inventory.json"]),oldInventory=JSON.parse(oldFiles["import_inventory.json"]);
  need("Inventory source hash/length",inventory.source_sha256===H(source)&&inventory.source_bytes===B(source));
  need("All 79 dependency rows unchanged",inventory.modules.length===79&&canon(inventory.modules)===canon(oldInventory.modules));
  need("All direct dependency imports unchanged",canon(inventory.direct_imports)===canon(oldInventory.direct_imports));
  need("79 accepted / 80 complete closure",inventory.accepted_dependency_modules===79&&inventory.prospective_complete_closure===80);
  need("No missing old generic object enters closure",inventory.missing_generic_modules_in_new_import_closure.length===0);
  for(const [p,raw] of Object.entries(oldFiles)){need("Original32 history bytes "+p,files["history/dependency_repair_0001/"+p]===raw);need("Original32 immutable blob retained "+p,typeof input.blobs["history/dependency_repair_0001/"+p]==="string"&&/^[0-9a-f]{40}$/.test(input.blobs["history/dependency_repair_0001/"+p]));}
  const finding=JSON.parse(files["api/independent_recursion_finding.json"]);
  need("Exact independent source/API finding",H(files["api/independent_recursion_finding.json"])==="7aa6123fc9de10d9dbc3c3981707976ae35d16058e8779495023190b039e13a2");
  need("Existing actual accepted alias scan retained",finding.scanned_imports.length===79&&finding.scanned_imports.every(x=>x.old_alias_found===false));
  need("Pinned core recursor declaration",finding.core.sha256==="ac00ff81d233484bc2473f3a9c639dff10a749d3cc77530c7f144e77cfe8045a"&&finding.core.declaration.includes("def strongRecOn")&&finding.core.declaration.includes("(ind : ∀ n, (∀ m, m < n → motive m) → motive n)"));
  need("Existing accepted use retained",finding.accepted_usage.exact_lines.includes("| ind n ih =>")&&finding.accepted_usage.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  const lookup=s=>s.slice(s.indexOf('elab "nativeDepthAcceptedCardinality"'),s.indexOf("\n\n",s.indexOf('elab "nativeDepthAcceptedCardinality"')));
  need("Accepted private cardinality lookup unchanged",lookup(source)===lookup(old));
  need("No target call in this source metadata repair",d.source_compiles===0&&d.proof_replays===0);
  return {schema:"p196-depth-recursor-repair-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:checks.length,checks_detail:checks,source_sha256:H(source),source_bytes:B(source),original_source_sha256:H(old),source_compiles:0,checker_calls:0,accepted_import_builds:0,accepted_import_replays:0,controls:0,native_queries:0};
};
