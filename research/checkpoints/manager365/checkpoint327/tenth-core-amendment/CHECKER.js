return function check(I){
 const H=Function(I.hash.body)(),P=Function(I.parser.body)(),A=Function(I.audits.body+";return audits;")();
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd(),scan=s=>P.scan(s).map(d=>{const z=clean(d.declaration);return{...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
 for(const[k,v]of Object.entries(I))add("Whole identity "+k,same(H.ident(v.body),v.identity));
 const old=scan(I.old_source.body),now=scan(I.source.body),inv=JSON.parse(I.inverse.body);
 add("Exact3 proof spans",inv.source_spans.length===3);
 let body=I.old_source.body;
 for(const[s,i]of inv.source_spans.map((s,i)=>[s,i])){add("Unique forward source span "+i,body.split(s.before).length===2);body=body.replace(s.before,s.after);add("Only core tactic form "+i,s.after.trim().split("\n").map(x=>x.trim()).join("\n")==="apply Classical.byContradiction\nintro "+s.before.trim().slice("by_contra ".length));}
 add("Exact forward source",body===I.source.body);
 for(const[s,i]of inv.source_spans.slice().reverse().map((s,i)=>[s,i])){add("Unique reverse source span "+i,body.split(s.after).length===2);body=body.replace(s.after,s.before);}
 add("Exact source inverse",body===I.old_source.body);
 add("All12 declarations retained",old.length===12&&now.length===12);
 for(let i=0;i<old.length;i++){
  const a=old[i],b=now[i];
  add("Name/visibility unchanged "+a.name,a.name===b.name&&a.private===b.private&&a.kind===b.kind);
  add("Complete header unchanged "+a.name,a.header===b.header);
  add("Full argument list unchanged "+a.name,same(a.args,b.args)&&a.binders===b.binders);
  add("Complete type unchanged "+a.name,a.type===b.type);
  if(a.name!=="same_seventeen_tenth_return")add("Unchanged full declaration "+a.name,a.declaration===b.declaration);
  if(a.kind==="def")add("Unchanged definition body "+a.name,a.body===b.body);
 }
 add("Exactly one proof body changed",same(old.filter((d,i)=>d.body!==now[i].body).map(d=>d.name),["same_seventeen_tenth_return"]));
 add("All3 old positive goal sites",same(inv.source_spans.map(s=>s.goal),["10 < W","returnIndex = 10","g 10 < 10"]));
 add("Old tactic count3",(I.old_source.body.match(/\bby_contra\b/g)||[]).length===3);
 add("New unsupported tactic count0",!/\bby_contra\b/.test(P.mask(I.source.body)));
 add("Three core applications",(I.source.body.match(/apply Classical\.byContradiction/g)||[]).length===3);
 add("No new import",same([...I.old_source.body.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...I.source.body.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
 add("No new axiom or bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(P.mask(I.source.body)));
 add("Foundation established four applications",(I.foundation.body.match(/apply Classical\.byContradiction/g)||[]).length===4);
 add("External exact original site",I.external_source.body.split("\n")[28].trim()==="by_contra small");
 add("External actual unknown tactic log",I.external_log.body.includes(":29:3: error: unknown tactic"));
 add("External source distinct",I.external_source.identity.git_blob!=="8b3aff354dc0f147d791a27cbba5db98ab3f6c5b");
 let x=JSON.parse(I.old_api.body);
 const at=(obj,path)=>path.slice(0,-1).reduce((v,k)=>v[k],obj);
 for(const[o,i]of inv.api_json_operations.map((o,i)=>[o,i])){
  const target=at(x,o.path),key=o.path[o.path.length-1];
  add("API original value "+i,o.before_absent?!Object.prototype.hasOwnProperty.call(target,key):same(target[key],o.before));
  target[key]=o.after;
 }
 add("API exact forward bytes",JSON.stringify(x,null,2)+"\n"===I.api.body);
 for(const o of inv.api_json_operations.slice().reverse()){const target=at(x,o.path),key=o.path[o.path.length-1];if(o.before_absent)delete target[key];else target[key]=o.before;}
 add("API exact inverse bytes",JSON.stringify(x,null,2)+"\n"===I.old_api.body);
 const api=JSON.parse(I.api.body);
 add("API selected new source",same(api.selected.source,I.source.identity));
 add("API public unchanged",same(api.selected.public,I.public.identity)&&same(inv.public_unchanged,I.public.identity));
 add("API full unchanged",same(api.selected.full,I.full.identity)&&same(inv.full_unchanged,I.full.identity));
 for(const d of now){const a=api.own.find(a=>a.name===d.name);add("API full declaration "+d.name,!!a&&clean(a.declaration)===d.declaration);add("API full type and arguments "+d.name,!!a&&a.type===d.type&&same(a.args,d.args));}
 const pub=A(I.public.body,P),full=A(I.full.body,P),own=now.filter(d=>!d.private);
 add("Public2/26/1",pub.length===2&&pub.reduce((s,b)=>s+b.args.length,0)===26&&pub.filter(b=>/\brfl\b/.test(b.proof)).length===1);
 add("Full287/2299/157",full.length===287&&full.reduce((s,b)=>s+b.args.length,0)===2299&&full.filter(b=>/\brfl\b/.test(b.proof)||(/constructor/.test(b.proof)&&/h\.carry_bounds/.test(b.proof))).length===157);
 for(const d of own){const b=pub.find(b=>b.query===d.qualified);add("Existing public type "+d.name,!!b&&P.mask(b.binders).replace(/\s+/g," ").trim()===P.mask(d.binders).replace(/\s+/g," ").trim()&&same(b.args,d.args));}
 add("Preserved original complete",inv.original_complete.git_blob==="cc0fdf2e2d61fa2410982d36c1dbadc2f8728bb5");
 add("Preserved original receipt",inv.original_receipt.git_blob==="bd765a8ea2929f2a542f101ebe36235a706a0a05");
 return{schema:"p196.agent390.q617-tenth.core-tactic-checks.v1",status:"SOURCE_ONLY_UNCOMPILED",comparisons:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),checks:C,execution:{cloud_js_text_data:true,lean:0,host:0,native:0,provider:0,ref:0,enumeration:0},qualification:"Exact finite source/API compatibility amendment only. External known failure is distinct; no current source or ancestor elaboration is claimed."};
};