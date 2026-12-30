return function check(input,H) {
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sig=p=>[p.bytes,p.sha256,p.git_blob||p.git_blob_sha1].join(":");
 const sha1=/^[0-9a-f]{40}$/,sha256=/^[0-9a-f]{64}$/,pathok=p=>typeof p==="string"&&p.startsWith("research/checkpoints/")&&!p.includes("\\")&&!p.split("/").some(x=>x===".."||x==="."||x==="");
 const idok=p=>Number.isSafeInteger(p.bytes)&&p.bytes>0&&p.bytes<=64*1024*1024&&sha1.test(p.git_blob_sha1)&&sha256.test(p.sha256);
 for(const key of ["helper","tests","base_decoder","git_helper"])check(key+" complete byte identity",sig(H.pin(input[key].body))===sig(input[key].pin));
 const match=input.helper.body.match(/BINDINGS = ([\s\S]*?)\nMAX_MANIFEST_BYTES/);
 const bindings=JSON.parse(match[1]);check("embedded exact21 bindings",same(bindings,input.bindings)&&Object.keys(bindings).length===21);
 check("all18 synthetic tests defined",(input.tests.body.match(/^    def test_/gm)||[]).length===18);
 check("mandatory actual loop and no skip",input.tests.body.includes("for name, binding in audit.BINDINGS.items():")&&!/@unittest\.skip|skipTest\(/.test(input.tests.body));
 check("reuses bounded original decoder",input.helper.body.includes("original.decode_object(row, b\"".replace("b\"","b\""))&&input.base_decoder.body.includes('stream.read(row["expected_object"]["bytes"]+1)'));
 check("no subprocess or network entry except established Git read helper",!/(?:requests\.|urllib\.|urlopen\(|subprocess\.(?:run|Popen|check_))/.test(input.helper.body));
 const partmap=new Map(),objectmap=new Map(),allmap=new Map(),commits=new Set(),partcommits=new Set();
 let objects=0,parts=0,raw=0,sideOccurrences=0;
 for(const f of input.manifests){
  const b=bindings[f.path],v=JSON.parse(f.body),p=H.pin(f.body);check(f.path+" exact bytes",!!b&&sig(p)===sig(f.pin)&&sig(p)===sig(b.pin));
  check(f.path+" closed inactive scope",v.schema==="p196-closed-accepted-object-carriers-v1"&&v.complete===true&&v.activation_enabled===false&&same(v.unresolved,[])&&same(v.target_order,b.targets));
  const mods=v.objects.map(o=>o.module),imports=v.accepted_imports;check(f.path+" exact provider keys",mods.length===b.provider_count&&new Set(mods).size===mods.length&&same([...mods].sort(),Object.keys(imports).sort()));
  const active=new Set(),done=new Set();let acyclic=true;
  function visit(m){if(m==="Std"||m==="Lean")return;if(!Object.hasOwn(imports,m)||active.has(m)){acyclic=false;return;}if(done.has(m))return;const a=imports[m];if(!Array.isArray(a)||new Set(a).size!==a.length){acyclic=false;return;}active.add(m);for(const dep of a)visit(dep);active.delete(m);done.add(m);}
  for(const m of mods)visit(m);check(f.path+" closed acyclic graph",acyclic&&done.size===mods.length);
  let np=0,nr=0,valid=true,compressed=true;const local=new Set();
  function declaration(d,ispart){const key=d.commit+":"+d.path;commits.add(d.commit);if(ispart)partcommits.add(d.commit);if(allmap.has(key)&&sig(allmap.get(key))!==sig(d))valid=false;allmap.set(key,d);valid=valid&&idok(d)&&sha1.test(d.commit)&&pathok(d.path)&&(d.mode===undefined||d.mode==="100644");if(ispart)partmap.set(key,d);}
  function walk(x){if(Array.isArray(x)){for(const a of x)walk(a);}else if(x&&typeof x==="object"){if(["commit","path","git_blob_sha1","bytes","sha256"].every(k=>Object.hasOwn(x,k))){declaration(x,false);sideOccurrences++;}for(const a of Object.values(x))walk(a);}}
  for(const o of v.objects){
   objects++;nr+=o.expected_object.bytes;raw+=o.expected_object.bytes;
   valid=valid&&idok(o.expected_object)&&o.expected_object.permissions===420&&["gzip","base64-gzip","base64"].includes(o.encoding);
   const oid=o.expected_object.git_blob_sha1;if(objectmap.has(oid)&&sig(objectmap.get(oid))!==sig(o.expected_object))valid=false;objectmap.set(oid,o.expected_object);
   if(o.compressed_object)compressed=compressed&&same(Object.keys(o.compressed_object).sort(),["bytes","git_blob_sha1","sha256"])&&idok(o.compressed_object);
   let offset=0;valid=valid&&Array.isArray(o.parts)&&o.parts.length>0;
   for(let i=0;i<o.parts.length;i++){const d=o.parts[i],key=d.commit+":"+d.path;valid=valid&&d.order===i+1&&!local.has(key)&&(d.offset===undefined||d.offset===offset);local.add(key);offset+=d.bytes;parts++;np++;declaration(d,true);}
   valid=valid&&offset<=128*1024*1024;walk(o.admission);walk(o.provenance);
  }
  check(f.path+" original carrier identities/order/modes/bounds",valid);check(f.path+" compressed exact identity keys",compressed);check(f.path+" original exact totals",np===b.part_count&&nr===b.declared_raw_bytes);
 }
 const extra=[...commits].filter(x=>!partcommits.has(x)).sort();
 check("complete manifest case count",input.manifests.length===21);
 check("observed exact aggregate",objects===843&&parts===2460&&raw===1950107024&&objectmap.size===60&&partmap.size===227);
 return {schema:"p196-closed-provider-author-result-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,totals:{cases:input.manifests.length,object_occurrences:objects,part_occurrences:parts,declared_raw_bytes:raw,unique_objects:objectmap.size,unique_parts:partmap.size,all_path_pins:allmap.size,side_occurrences:sideOccurrences},required_metadata:{all_commits:[...commits].sort(),part_commits:[...partcommits].sort(),additional_side_commits:extra,declarations:[...allmap.values()]},python:"NOT_RUN",object_payloads_decoded:0,native:"NOT_RUN"};
}
