
return function checkMetadata(input, H) {
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
  function stable(v){if(Array.isArray(v))return "["+v.map(stable).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";return JSON.stringify(v);}
  const inv=JSON.parse(input.inventory), peer=input.closed_peer_inputs;
  check("fixed.inventory.pin",stable(H.pin(input.inventory))===stable(input.inventory_pin));
  check("fixed.counts",stable(inv.counts)===stable({manifests:21,unique_explicit_references:256,commits:55}));
  check("bindings.literal.selected",stable(inv.manifest_bindings)===stable(Object.fromEntries(Object.entries(peer.bindings).map(([k,v])=>[k,v.pin]))));
  const rows=new Map(), origins={}, duplicateDeclarations=[];
  function walk(v,into){if(Array.isArray(v)){for(const x of v)walk(x,into);}
    else if(v&&typeof v==="object"){if(["commit","path","git_blob_sha1","bytes","sha256"].every(k=>Object.prototype.hasOwnProperty.call(v,k)))into.push(v);for(const x of Object.values(v))walk(x,into);}}
  for(const [path,pin]of Object.entries(inv.manifest_bindings)){
    const matches=peer.files.filter(f=>f.role==="complete_original_manifest"&&f.blob===pin.git_blob);
    check("manifest.body.available:"+path,matches.length===1);
    if(matches.length!==1)continue;
    const f=matches[0];
    check("manifest.whole.identity:"+path,stable(H.pin(f.text))===stable(pin));
    const doc=JSON.parse(f.text),decl=[];
    for(const object of doc.objects){decl.push(...object.parts);walk(object.admission,decl);walk(object.provenance,decl);}
    for(const d of decl){
      const r={commit:d.commit,path:d.path,mode:d.mode===undefined?"100644":d.mode,bytes:d.bytes,sha256:d.sha256,git_blob_sha1:d.git_blob_sha1};
      const key=r.commit+"\u0000"+r.path;
      if(rows.has(key)){if(stable(rows.get(key))!==stable(r))duplicateDeclarations.push({key,previous:rows.get(key),selected:r});}
      else{rows.set(key,r);origins[key]=[];}
      origins[key].push(path);
    }
  }
  check("declarations.no.conflicting.duplicate",duplicateDeclarations.length===0,duplicateDeclarations);
  const exact=[...rows.values()].sort((x,y)=>x.commit<y.commit?-1:x.commit>y.commit?1:x.path<y.path?-1:x.path>y.path?1:0);
  check("declarations.unique.count",exact.length===256);
  check("declarations.whole.exact.order",stable(exact)===stable(inv.entries));
  const selected=new Map(inv.entries.map(r=>[r.commit+"\u0000"+r.path,r]));
  for(const row of exact){const key=row.commit+"\u0000"+row.path;
    check("declaration.literal:"+row.commit+":"+row.path,stable(row)===stable(selected.get(key)));
    check("declaration.metadata.domain:"+row.commit+":"+row.path,
      /^[0-9a-f]{40}$/.test(row.commit)&&/^[0-9a-f]{40}$/.test(row.git_blob_sha1)&&
      /^[0-9a-f]{64}$/.test(row.sha256)&&row.mode==="100644"&&Number.isSafeInteger(row.bytes)&&row.bytes>0&&row.bytes<=64*1024**2&&
      row.path.startsWith("research/checkpoints/")&&!/[:\\\x00-\x1f\x7f]/.test(row.path)&&row.path.split("/").every(s=>s&&s!=="."&&s!==".."&&s.toLowerCase()!==".git"));
  }
  const commits=[...new Set(exact.map(x=>x.commit))].sort();
  check("commits.count",commits.length===55);
  check("commits.literal.order",stable(commits)===stable(inv.commits));
  return {schema:"p196.independent.diagnostic.metadata-source-check.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,manifest_count:Object.keys(inv.manifest_bindings).length,unique_manifest_bodies:new Set(Object.values(inv.manifest_bindings).map(p=>p.git_blob)).size,reference_count:exact.length,commit_count:commits.length,checks,qualification:"Independently derived declaration metadata from exact retained manifest bodies. No historical payload, Git fetch command, Python code, archive, native proof or object has been executed or acquired."};
};