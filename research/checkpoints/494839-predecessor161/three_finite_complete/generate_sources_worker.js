"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const ROOT=__dirname,OUT=path.join(ROOT,"generated");
function pin(x){const b=Buffer.isBuffer(x)?x:Buffer.from(x);return{git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")};}
function save(name,value){const t=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n",p=path.join(OUT,name);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,t,{flag:"wx"});return pin(t);}
const raw=fs.readFileSync(path.join(ROOT,"extraction_attempt01/RESULT_DATA.json"));
if(pin(raw).git_blob!=="917b247c6ca625de5f56c9bd081f6cb24013378e")throw Error("DATA_PIN");
const data=JSON.parse(raw),generatorPath=path.join(ROOT,"generate_three_depth_sources.js"),generator=pin(fs.readFileSync(generatorPath));
const priorText=fs.readFileSync(path.join(ROOT,"reference/old_source_index.json"),"utf8"),prior=JSON.parse(priorText);
const expectedPrior="8fd2461ad5fd9762052c9decdfaca3081b4283dd";
if(pin(priorText).git_blob!==expectedPrior&&pin(priorText.slice(0,-1)).git_blob!==expectedPrior)throw Error("PRIOR_INDEX_PIN");
fs.mkdirSync(OUT,{recursive:false});
save("GENERATION_STARTED.json",{data:pin(raw),generator,prior_index:expectedPrior,query_calls:0,Lean_invocations:0});
const started=Date.now(),g=require(generatorPath).generateThreeDepthFourRootSources(data);
const fileRows=[],declarations=[],publicRows=[],prints=[];
for(const f of g.files){
 const p=save(f.path,f.text),decls=[],matches=Array.from(f.text.matchAll(/^(def|theorem)\s+([A-Za-z0-9_]+)/gm));
 const cuts=Array.from(f.text.matchAll(/^(?:def|theorem|#print axioms|end)\b/gm),m=>m.index);
 for(const m of matches){const start=m.index,end=cuts.find(x=>x>start)??f.text.length,rawDecl=f.text.slice(start,end),full=rawDecl.trimEnd(),k=full.indexOf(":=");if(k<0)throw Error("DECLARATION_SEPARATOR");
  const left=full.slice(0,k),right=full.slice(k+2),type=left.trimEnd(),body=right.trimStart(),separator=left.slice(type.length)+":="+right.slice(0,right.length-body.length);
  if(type+separator+body!==full)throw Error("FULL_DECLARATION_RECONSTRUCTION");
  const declaration={kind:m[1],name:m[2],full,type,body,separator,full_pin:pin(full+"\n"),type_pin:pin(type+"\n"),body_pin:pin(body+"\n"),source_span:{start,end,pin:pin(rawDecl)}};
  const r={module:f.module,source:p,qualifiedName:g.namespace+"."+m[2],declaration};decls.push(r);declarations.push(r);
  if(/^(oneGuard|seed|seed_triple_cover|emptyOne53|emptyTwo53|emptyThree53|(?:one|two|three)(?:Tree|At|Step)\d+)$/.test(m[2]))publicRows.push(r);
 }
 const ownPrints=Array.from(f.text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm),m=>g.namespace+"."+m[1]);
 for(const n of ownPrints)if(!decls.some(d=>d.qualifiedName===n))throw Error("AXIOM_NAME_NOT_OWN_DECLARATION "+n);
 prints.push(...ownPrints);
 fileRows.push({module:f.module,path:f.path,suffix:f.suffix,kind:f.kind,phase:f.phase,imports:f.imports,prior_status:"NOT_INVOKED",pin:p,axiom_names:ownPrints,declaration_count:decls.length});
}
const current=new Set(fileRows.map(f=>f.module)),seen=new Set(),priorByModule=new Map(prior.files.map(f=>[f.module,f]));
for(const f of fileRows){for(const i of f.imports)if(current.has(i)&&!seen.has(i))throw Error("NONTOPOLOGICAL_IMPORT "+i);seen.add(f.module);}
const external=[...new Set(fileRows.flatMap(f=>f.imports).filter(m=>!current.has(m)))].sort().map(m=>{
 if(m==="P196.W20ScalarT240.PrefixTreeThreeDepth")return{module:m,pin:{git_blob:"f74b44efb872e3c229d945c9edf6af456bc7d5b4",bytes:11922,sha256:"df75b1d06ba557e42f14d5a73db4a15bf62a715505aefa3d6b030569c1110fd8"},qualification:"SOURCE_PEER_CLOSED_NATIVE_NOT_INVOKED"};
 const p=priorByModule.get(m);if(!p)throw Error("UNBOUND_EXTERNAL_IMPORT "+m);return{module:m,pin:p.pin,imports:p.imports,qualification:p.prior_status,prior_source_index:expectedPrior};});
const counts={files:fileRows.length,source_bytes:fileRows.reduce((n,f)=>n+f.pin.bytes,0),declarations:declarations.length,public_declarations:publicRows.length,axiom_prints:prints.length,parts:g.parts.length,groups:g.groups.length,seed_parts:g.seedCases.length,seed_closed_cases:g.seedCases.reduce((n,r)=>n+r.closed_cases,0),max_rows_per_part:Math.max(...g.parts.map(p=>p.rows.length)),max_parts_per_group:Math.max(...g.groups.map(x=>x.chunks.length)),fresh_rows:g.phases.reduce((n,p)=>n+p.one_count+p.two_count+p.three_count,0),external_imports:external.length};
const idx={schema:"p196-three-depth-four-root-source-index-v1",status:"ALL_SOURCES_NOT_INVOKED",namespace:g.namespace,data:pin(raw),generator,prior_source_index:expectedPrior,helper:external.find(x=>x.module.endsWith("PrefixTreeThreeDepth")),counts,files:fileRows,build_order:g.build_order,external_imports:external,query_calls:0,native_invocations:0};
const indexPin=save("SOURCE_INDEX.json",idx);
const apiPin=save("PUBLIC_API.json",{schema:"p196-three-depth-four-root-complete-public-api-v1",source_index:indexPin,namespace:g.namespace,records:publicRows,status:"NOT_INVOKED"});
const declPin=save("DECLARATIONS.json",{schema:"p196-three-depth-four-root-complete-declaration-identity-v1",source_index:indexPin,records:declarations});
const partPin=save("PARTITIONS.json",{schema:"p196-three-depth-four-root-exact-partitions-v1",data:pin(raw),source_index:indexPin,phases:g.phases,parts:g.parts,groups:g.groups,seed_cases:g.seedCases});
const graphPin=save("IMPORTS_AND_PRINTS.json",{schema:"p196-three-depth-four-root-source-import-print-projection-v1",source_index:indexPin,files:fileRows,build_order:g.build_order,external_imports:external,qualification:"Only direct external interfaces are projected here; all transitive imports retain their existing original source/object qualification. No native gate is changed."});
const receipt={status:"SOURCE_GENERATION_COMPLETE_ALL_NOT_INVOKED",elapsed_ms:Date.now()-started,generator,data:pin(raw),source_index:indexPin,public_api:apiPin,declarations:declPin,partitions:partPin,imports:graphPin,counts,query_calls:0,native_invocations:0};
save("GENERATION_RECEIPT.json",receipt);process.stdout.write(JSON.stringify(receipt)+"\n");
