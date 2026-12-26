function validateSixtyPeer(files,binding,rest,readbacks,h,D){
const results=[],check=(id,ok)=>results.push({id,pass:!!ok}),J=JSON.stringify,P=p=>JSON.parse(files[p]),imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
const src=files["RootEightPhaseFortyThreeTwoSixty.lean"],hs=P("complete_headers.json"),ds=P("complete_definitions.json"),dep=P("dependency_bindings.json"),api=P("api_contracts.json"),core=P("authority/core607.json"),reg=P("registry.json"),man=P("manifest.json");
check("subject",h.sha256(src)===binding.source.sha256&&h.utf8(src).length===34555);
check("ancestry",rest.sha===binding.commit&&rest.commit.tree.sha===binding.tree&&rest.parents.length===1&&rest.parents[0].sha===binding.sole_parent);
check("complete_delta",rest.files.length===98&&Object.keys(files).length===98&&readbacks.length===98);
const actual=new Map(rest.files.map(f=>[f.filename.slice(binding.prefix.length+1),f])),rb=new Map(readbacks.map(r=>[r.path,r]));
for(const b of binding.files){const f=actual.get(b.path),r=rb.get(b.path),s=files[b.path];check("current."+b.path,!!f&&f.status==="added"&&f.filename===binding.prefix+"/"+b.path&&f.sha===b.git_blob&&r?.git_blob===f.sha&&h.sha256(s)===b.sha256&&h.utf8(s).length===b.bytes&&r.sha256===b.sha256&&r.bytes===b.bytes);}
check("bytes",readbacks.reduce((n,r)=>n+r.bytes,0)===1624548);
check("manifest",man.files.length===97&&man.files.every(m=>h.sha256(files[m.path])===m.sha256&&h.utf8(files[m.path]).length===m.bytes&&actual.get(m.path)?.sha===m.git_blob)&&!man.files.some(m=>m.path==="manifest.json"));
check("new_counts",hs.length===18&&ds.length===9&&hs.filter(x=>!x.private).length===11&&[...src.matchAll(/^(?:private )?theorem\s+(\w+)/gm)].length===18);
for(const b of hs){const n=b.full_name.split(".").at(-1),head=D(src,n),body=D(src,n,"body");check("body."+n,head===b.header&&h.sha256(head)===b.header_sha256&&body===b.body&&body.startsWith((b.private?"private ":"")+"theorem "+n));check("audit."+n,b.private||src.includes("#print axioms "+n));}
for(const d of ds)check("def."+d.name,D(src,d.name,"definition")===d.definition&&h.sha256(d.definition)===d.sha256);
check("no_escapes",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(src.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
check("options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000"].every(x=>src.includes(x)));
check("imports",J(imports(src))===J(dep.direct_imports));
check("core607",core.accepted_count===607&&core.pairs.length===607&&h.sha256(files["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
const cm=new Map(core.pairs.map(p=>[p.module,p])),sm=new Map(dep.suppliers.map(s=>[s.module,s]));let accepted=0,pending=0;
for(const s of dep.suppliers){const t=files[s.path];check("supplier."+s.module,h.sha256(t)===s.sha256&&h.utf8(t).length===s.bytes&&actual.get(s.path)?.sha===s.git_blob&&J(imports(t))===J(s.imports));if(s.accepted_tuple){accepted++;const c=cm.get(s.module),a=s.accepted_tuple;check("accepted."+s.module,!!c&&c.module===a.module&&c.source_sha256===a.source_sha256&&c.object_sha256===a.object_sha256&&J(c.imports)===J(a.imports)&&c.source_sha256===s.sha256);}else{pending++;const p=s.independent_peer,t=files[p.path];check("peer."+s.module,h.sha256(t)===p.sha256&&h.utf8(t).length===p.bytes&&actual.get(p.path)?.sha===p.git_blob&&t.includes(s.sha256));}}
check("supplier_counts",dep.suppliers.length===44&&accepted===27&&pending===17);
for(const a of [...api.project,...api.standard]){const t=files[a.source_path],n=a.name.split(".").at(-1);check("api."+a.name,h.sha256(t)===a.source_sha256&&D(t,n,a.kind==="header"?"header":"definition")===a.contract&&h.sha256(a.contract)===a.contract_sha256);}
for(const m of api.inherited_macros){const t=files[m.source_path];check("macro."+m.name,h.sha256(t)===m.source_sha256&&t.includes(m.full_macro)&&m.full_macro.includes("Lean.mkPrivateNameCore"));}
check("api_counts",api.project.length===46&&api.standard.length===5&&api.inherited_macros.length===1&&api.new_source_private_api_invocations.length===0);
const seen=new Set(),aa=[],pp=[],ee=[];function walk(m){if(seen.has(m))return;seen.add(m);if(!m.startsWith("P196.")){ee.push(m);return;}if(m===reg.module){pp.push(m);imports(src).forEach(walk);return;}const c=cm.get(m),s=sm.get(m);if(c){aa.push(m);c.imports.forEach(walk);}else if(s){pp.push(m);s.imports.forEach(walk);}else check("missing."+m,false);}walk(reg.module);
const reach=P("reachability.json");check("graph",J(aa.sort())===J(reach.accepted607_reachable)&&J(pp.sort())===J(reach.pending_reachable)&&J(ee.sort())===J(reach.runtime_imports));
const fr=P("literal_frames.json"),ft=files[fr.full_table_path],rows=[...D(ft,"frames","definition").matchAll(/\{[^\n]*\}/g)].map(m=>m[0]);check("full_frames",h.sha256(ft)===fr.full_table_sha256&&rows.length===76);for(const r of fr.selected_rows)check("frame."+r.phase,rows[r.phase]===r.literal.replace(/,\s*$/,""));
function frame(s){const o={};for(const m of s.matchAll(/(\w+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)/g))o[m[1]]=m[2];return o;}function modified(s){return Object.assign(frame(s),{highIn:"1",lowHead0:"[7]",lowHead1:"[7]",highRight0:"[7]",highRight1:"[7]",suffix0:"true",suffix1:"true",targetRight:"[14]"});}
check("phase57_reuse",J(modified(rows[51]))===J(modified(rows[57])));
const old=api.project.find(a=>a.name==="TwoFiftyFiveWords").contract,nw=D(src,"TwoSixtyWords","definition"),cut=nw.indexOf(" ∧\n    p=0 ∧");check("literal25",cut>0&&nw.slice(0,cut).replace("TwoSixtyWords","TwoFiftyFiveWords")===old);
for(const [n,o]of [["returning_phase43_two_sixty","returning_phase43_two_fiftyfive"],["returning_phase12_two_second9_two_sixty","returning_phase12_two_second9_two_fiftyfive"]])check("physical_header."+n,D(src,n).replace(n,o).replace("TwoFiftyFiveWords Q ∧\n      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q :=","TwoFiftyFiveWords Q :=")===api.project.find(a=>a.name===o).contract);
check("whole_maps",["phase56Prefix (Q 56)=Q 57++[16]","phase58Prefix (Q 58)=Q 59++[10]","Q 60=N152CarrySeparation.NeutralRunInverse.aligned (Q 59) 0 1","phase60Prefix (Q 60)=5::Q 61"].every(s=>src.includes(s)));
return{schema:"p196-independent-sixty-static-validation/v1",status:results.every(r=>r.pass)?"PASS":"FAIL",checks:results.length,results,graph:{accepted:aa,pending:pp,external:ee},scope:"Text/API/metadata only; full mathematical body review is recorded separately.",execution:{compiler:0,kernel:0,source:0,accepted_replay:0,scalar_enumeration:0,object:0,archive:0,ref:0}};
}
