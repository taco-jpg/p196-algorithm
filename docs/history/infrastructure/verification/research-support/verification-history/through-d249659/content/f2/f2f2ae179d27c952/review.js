return function review(input,H) {
 const rows=[]; const check=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail?{detail}:{})});
 const canon=x=>JSON.stringify(x,function(k,v){return v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v;});
 const eq=(a,b)=>canon(a)===canon(b), pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.git_blob_sha1});
 check("selected-source",H.pin(input.source).git_blob==="a8bb4bfdb4afa51d3d9cbbf29c01c703a8874499");
 check("selected-tests",H.pin(input.tests).git_blob==="87bb3d94ec4ec1c4ab39421e766c09fbc7e0ded3");
 const start=input.source.indexOf("BINDINGS = ")+11,end=input.source.indexOf("\n\n\ndef verify_admitted",start),bindings=JSON.parse(input.source.slice(start,end));
 check("literal-nine-bindings",Object.keys(bindings).length===9&&eq(bindings,input.metadata.bindings));
 const records=[...input.metadata.manifests,...input.metadata.custody],map=new Map(records.map(r=>[r.path,r]));
 check("36-distinct-texts",map.size===36&&records.length===36);
 for(const r of records){check("text/"+r.path,eq(H.pin(r.content),pin(r.pin)));const parent=r.path.slice(0,r.path.lastIndexOf("/"));const item=input.directories[parent]?.find(x=>x.path===r.path);check("actual-N-path/"+r.path,item?.type==="file"&&item.sha===r.pin.git_blob&&item.size===r.pin.bytes);}
 let objects=0,parts=0,bytes=0;
 for(const[name,b]of Object.entries(bindings)){
  const m=JSON.parse(map.get(name).content),prefix=name.slice(0,name.lastIndexOf("/")+1),receipt=JSON.parse(map.get(prefix+"LEAN_VERIFICATION.redacted.json").content);
  check("manifest/"+name,eq(pin(b.manifest),map.get(name).pin));
  check("wire/"+name,H.sha256(H.utf8(canon(m)))===b.canonical_wire_sha256);
  check("receipt/"+name,eq(pin(b.receipt),map.get(prefix+"LEAN_VERIFICATION.redacted.json").pin)&&eq(pin(m.public_receipt),pin(b.receipt)));
  check("scope/"+name,m.schema==="p196-public-admitted-evidence-v1"&&eq(m.target_order,[b.module])&&eq(m.admitted_modules,b.kind==="admitted"?[b.module]:[])&&m.provider_file_exports===0);
  check("original-run/"+name,receipt.github.GITHUB_RUN_ID===String(b.original_run_id)&&receipt.github.GITHUB_SHA===b.original_head&&receipt.modules[0].status===b.item_status);
  for(const[file,p]of Object.entries(b.custody))check("custody/"+prefix+file,eq(pin(p),map.get(prefix+file).pin));
  if(b.kind==="admitted"){const a=JSON.parse(map.get(prefix+"ROOT_COMPONENT_ADMISSION.json").content),o=a.object;objects++;parts+=o.parts.length;bytes+=o.bytes;check("object/"+name,eq(pin(o),pin(m.files[4])));check("parts/"+name,o.parts.every((p,i)=>p.order===i+1&&p.path===prefix+"objects/"+b.module+"/part-"+String(i+1).padStart(4,"0")+".b64.txt"&&p.mode==="100644"&&p.bytes>0&&p.bytes<=262144&&p.bytes%4===0)&&o.parts.reduce((n,p)=>n+p.bytes,0)===4*Math.ceil(o.bytes/3));}
  else check("zero-admission/"+name,receipt.accepted_modules.length===0&&receipt.modules[0].accepted===false&&m.files.length===1);
 }
 check("aggregate",objects===7&&parts===40&&bytes===7228704,{objects,parts,bytes});
 check("33-fixtures",(input.tests.match(/    def test_/g)||[]).length===33);
 check("fail-closed",input.source.includes('require(name in BINDINGS, "Unreviewed PUBLIC_EXPORT manifest path")')&&input.source.includes('"status": "needs-schema-review"'));
 check("no-fresh-acceptance",input.source.includes('"compiler_acceptance_claimed": False')&&input.source.includes('"proofs_rerun_by_this_inspector": False'));
 check("no-network-process-write",!/(subprocess|requests\.|urllib|write_bytes|write_text)/.test(input.source));
 return {schema:"p196-public-export-distinct-source-review-v1",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,qualification:"Actual text identity, frozen N path and metadata review only. Python/AST/log rehash/object decoding NOT_RUN."};
};