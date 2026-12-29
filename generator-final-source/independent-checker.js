return function review(I,H,S,C,T){
 const checks=[],ok=(name,value,detail=null)=>{checks.push({name,pass:!!value,detail});if(!value)throw Error(name);};
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),eq=(a,b)=>C(a)===C(b);
 const whole=(body,p)=>{const h=S.createBlobHasher(p.bytes);for(let k=0;k<body.length;k+=100000)h.updateUtf8(body.slice(k,k+100000));return eq(h.digest(),pin(p));};
 const cur=Object.fromEntries(I.source.records.map(r=>[r.path,r])),prev=Object.fromEntries(I.previous.records.map(r=>[r.path,r]));
 ok("52 distinct complete records",I.source.records.length===52&&Object.keys(cur).length===52);
 for(const r of I.source.records){ok("whole current "+r.path,whole(r.complete_utf8,r));const ix=I.index.records.find(x=>x.path===r.path);ok("index tuple "+r.path,ix&&eq(pin(ix),pin(r))&&ix.filesystem_mode===r.filesystem_mode);}
 const pairs=I.parts.flatMap(p=>p.pairs);
 ok("18 pairs",pairs.length===18);
 let spans=0;
 for(const p of pairs){
  ok("whole before "+p.path,whole(p.before.complete_utf8,p.before.identity));ok("whole after "+p.path,whole(p.after.complete_utf8,p.after.identity));
  for(const [direction,start,end] of [["forward",p.before.complete_utf8,p.after.complete_utf8],["inverse",p.after.complete_utf8,p.before.complete_utf8]]){
   let body=start,b=H.utf8(start);const ss=p["sequential_"+direction];
   const sameBytes=(a,z)=>a.length===z.length&&a.every((v,k)=>v===z[k]);
   for(const [n,s] of ss.entries()){
    const offset=s.offset_utf8??s.offset,removed=H.utf8(s.old),inserted=H.utf8(s.new);
    ok(direction+" coordinate "+p.path+" "+n,Number.isInteger(offset)&&offset>=0&&offset+removed.length<=b.length);
    if(s.offset_utf16!==undefined)ok(direction+" dual coordinate "+p.path+" "+n,H.utf8(body.slice(0,s.offset_utf16)).length===offset);
    ok(direction+" literal "+p.path+" "+n,sameBytes(b.slice(offset,offset+removed.length),removed));
    const out=new Uint8Array(b.length-removed.length+inserted.length);out.set(b.slice(0,offset));out.set(inserted,offset);out.set(b.slice(offset+removed.length),offset+inserted.length);b=out;
    if(s.offset_utf16!==undefined)body=body.slice(0,s.offset_utf16)+s.new+body.slice(s.offset_utf16+s.old.length);
   }
   ok(direction+" whole result "+p.path,sameBytes(b,H.utf8(end)));
  }
  spans+=p.sequential_forward.length;
  const output=Object.values(cur).find(r=>r.git_blob===p.after.identity.git_blob);
  ok("after bound into SOURCE "+p.path,output&&output.complete_utf8===p.after.complete_utf8);
 }
 ok("23 spans in each direction",spans===23&&pairs.reduce((n,p)=>n+p.sequential_inverse.length,0)===23);
 const pairsByAfter=new Map(pairs.map(p=>[p.after.identity.git_blob,p]));
 for(const r of I.source.records.filter(r=>r.path.startsWith("worker/")||r.path.startsWith("outer/"))){
  const oldpath=r.path.startsWith("outer/")?r.path.slice(6):r.path,old=prev[oldpath];
  if(!old)continue;
  if(r.complete_utf8===old.complete_utf8)ok("literal predecessor "+r.path,true);
  else{const p=pairsByAfter.get(r.git_blob);ok("full accepted predecessor "+r.path,p&&p.before.complete_utf8===old.complete_utf8&&eq(p.before.identity,pin(old)));}
 }
 const j=p=>JSON.parse(cur[p].complete_utf8);
 for(const [path,prefix] of [["worker/source-manifest.json","worker/"],["outer/source-manifest.json","outer/"]]){
  const m=j(path);for(const [name,descriptor]of Object.entries(m.files)){const r=cur[prefix+name];ok("manifest current file "+path+" "+name,r&&eq(pin(descriptor),pin(r)));}
 }
 const wp=j("evidence/complete-current-worker-packet.json");
 for(const r of wp.records){ok("complete packet current "+r.path,cur["worker/"+r.path]&&cur["worker/"+r.path].complete_utf8===r.complete_utf8&&whole(r.complete_utf8,r));}
 function methods(code){const out={},lines=code.split("\n");for(let i=0;i<lines.length;i++){const m=lines[i].match(/^    def (test_[A-Za-z0-9_]+)\(/);if(!m)continue;let e=i+1;while(e<lines.length&&(!lines[e].trim()||/^ {8}/.test(lines[e])))e++;out[m[1]]=lines.slice(i,e).join("\n");}return out;}
 const corepair=I.parts[0].pairs.find(p=>p.path==="account_union.py"),testpair=I.parts[0].pairs.find(p=>p.path==="test_union_accounting.py");
 const oldMethods=methods(testpair.before.complete_utf8),newMethods=methods(testpair.after.complete_utf8);
 ok("20 mandatory focused names",Object.keys(oldMethods).length===20&&eq(Object.keys(oldMethods),Object.keys(newMethods)));
 const changed=Object.keys(oldMethods).filter(n=>oldMethods[n]!==newMethods[n]);
 ok("one focused method extended",changed.length===1&&newMethods[changed[0]]===oldMethods[changed[0]].replace(/\n*$/,"")+"\n        generator_rename_cases(self)\n");
 const checkpoints=methods(cur["worker/test_checkpoint_output_accounting.py"].complete_utf8);
 ok("16 literal checkpoint methods",Object.keys(checkpoints).length===16&&cur["worker/test_checkpoint_output_accounting.py"].complete_utf8===prev["worker/test_checkpoint_output_accounting.py"].complete_utf8);
 for(const name of ["test_context_fetch.py","test_preparation_mode.py"]){const a=methods(prev["tests/"+name].complete_utf8),b=methods(cur["outer/tests/"+name].complete_utf8);ok("9 literal outer methods "+name,Object.keys(a).length===9&&eq(a,b));}
 const oldOwner=JSON.parse(I.parts[3].pairs[0].before.complete_utf8),owner=j("DATA/owner-selection.json");
 ok("251 paths and247 literal documentation rows",owner.selected_paths.length===251&&eq(owner.selected_paths.slice(0,247),oldOwner.selected_paths.slice(0,247)));
 const component=j("DATA/generator-component.json"),entries=component.components[0].entries;
 ok("4 logical transitions",component.components.length===1&&entries.length===4);
 for(let n=0;n<4;n++){const row=owner.selected_paths[n+247],entry=entries[n];ok("current selected owner "+n,row.path===entry.path&&row.mode===entry.after.mode&&eq({git_blob:row.expected_current_identity.git_blob_sha1,bytes:row.expected_current_identity.bytes,sha256:row.expected_current_identity.sha256},pin(entry.after)));ok("owner not invented "+n,row.actual_owner_rows===null&&row.actual_post_baseline_origin===null);}
 const rename=entries[0],core=cur["worker/account_union.py"].complete_utf8;
 ok("exact rename source and destination",rename.rename_from==="research/prefixes/forward-invariant-census/repro/gen_fwd_agent124.py"&&rename.path==="research/prefixes/forward-invariant-census/repro/generate_forward_invariant_census.py");
 ok("literal generator and single original owner",eq(rename.before,rename.after)&&rename.rename_owner_preimage.git_blob==="2a4b260ab9f2c36f5be2203b8b8164ae5e029b9f"&&rename.rename_owner_preimage.bytes===712);
 ok("runtime complete owner precondition",core.includes('identity(encoded(before)) == entry["rename_owner_preimage"]')&&core.includes('editor.put("moves", before, after, meta)'));
 ok("current source remains before-owning selector",core.includes("selected_row = before if before is not None else after"));
 ok("four executable delta spans only",corepair.sequential_forward.length===4);
 const physical=j("physical/SOURCE.json"),pr=Object.fromEntries(physical.records.map(r=>[r.path,r]));
 for(const r of physical.records)ok("physical original whole "+r.path,whole(r.complete_utf8,r));
 const ov=JSON.parse(pr["physical/overlay.json"].complete_utf8);
 ok("physical five-operation universe",ov.operations.length===5&&eq(ov.counts,{add:1,modify:3,delete:1,net_files:0,net_bytes:51,raw_directories:6,unchanged_boundaries:44}));
 for(const name of ["REPORT.md","run.sh","compare_forward_sources.py"]){const a=pr["originals/"+name].complete_utf8,b=pr["derived/"+name].complete_utf8;ok("exact one basename "+name,a.split("gen_fwd_agent124.py").length===2&&a.replace("gen_fwd_agent124.py","generate_forward_invariant_census.py")===b);}
 for(const n of ov.raw_node_pairs){ok("raw before "+n.path,T.hashTree(n.before.entries)===n.before.sha);ok("raw after "+n.path,T.hashTree(n.after.entries)===n.after.sha);}
 const root=ov.raw_node_pairs.find(n=>n.path==="");ok("physical base and root",root.before.sha==="f3f1db631da397c1462cc22e37b61eaea5733d15"&&root.after.sha==="4a6bdb1a085cdb0454f5db190b50306939299b4c");
 const parentTree=new Map(ov.raw_node_pairs.map(n=>[n.path,n]));
 for(const n of ov.raw_node_pairs.filter(n=>n.path)){const p=n.path.includes("/")?n.path.slice(0,n.path.lastIndexOf("/")):"",name=n.path.split("/").at(-1),par=parentTree.get(p);ok("raw parent join "+n.path,par&&par.before.entries.find(e=>e.path===name)?.sha===n.before.sha&&par.after.entries.find(e=>e.path===name)?.sha===n.after.sha);}
 ok("executable mode retained",ov.operations.find(o=>o.path.endsWith("/run.sh")).before.mode==="100755"&&ov.operations.find(o=>o.path.endsWith("/run.sh")).after.mode==="100755");
 ok("exact source-only runtime scope",I.source.requirements.actual_authority===null&&I.source.requirements.actual_runtime===null&&I.source.requirements.final_context_fit===null);
 return {schema:"p196.generator.independent-root-source-checks.v1",decision:"PASS_STATIC_SOURCE_ONLY",checks,passing:checks.length,failures:[],pairs:18,spans:23,focused_methods:20,checkpoint_methods:16,outer_methods:18,Python_runs:0,native_runs:0,original_requests:0,actual_controls:null};
};