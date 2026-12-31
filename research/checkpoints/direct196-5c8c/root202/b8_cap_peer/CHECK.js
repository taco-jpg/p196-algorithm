return function review(I,H,getDecl){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),compact=s=>s.replace(/\s+/g," ").trim();
 const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
 const same=(a,b)=>JSON.stringify(pin(a))===JSON.stringify(pin(b));
 for(const [name,x]of Object.entries(I.files))ok("whole bytes "+name,same(H.pin(x.body),x.pin));
 const S=I.files.source.body,F=I.files.full.body,A=I.files.imported.body,P=JSON.parse(I.files.plan.body),C=JSON.parse(I.files.contracts.body),R=JSON.parse(I.files.originalReceipt.body),O=JSON.parse(I.files.originalPlan.body);
 const target=P.targets[0],contract=C.theorems[0],decl=getDecl(S,contract.name.split(".").pop()),header=decl.slice(0,decl.indexOf(":=")).replace(/^theorem\s+\S+\s*/,"").trim();
 ok("exact public endpoint",[...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]).join()==="actual_sixteen_ten_five_impossible");
 ok("complete caller contract",compact(header)===compact(contract.header));
 ok("full caller example",compact(F).includes("example "+compact(contract.header)+" :=")&&F.includes(contract.name+" "+contract.arguments));
 ok("original unweakened caller",header.includes("(room : 5≤n)")&&header.includes("(head : wordPrefix (columnSum d n) 3=[16,10,5])")&&!header.includes("(ht"));
 ok("exact target pins",same(target.source,I.files.source.pin)&&same(target.audit,I.files.full.pin)&&same(target.imported_audit,I.files.imported.pin));
 ok("exact imports",JSON.stringify([...S.matchAll(/^import (\S+)/gm)].map(x=>x[1]))===JSON.stringify(target.imports));
 for(const [name,s]of [["source",S],["full",F],["imported",A]]){
  ok("no proof escape "+name,!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
  ok("one axiom query "+name,[...s.matchAll(/^#print axioms (\S+)/gm)].length===1);
 }
 ok("uncompiled qualification",P.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null&&P.native_actions===0&&P.provider_replays===0);
 ok("exact closure counts",P.provider_count===138&&P.pending_provider_count===0&&P.node_count===139&&P.project_import_edges===210);
 const rows=[...Object.values(P.providers),...P.targets],pos=Object.fromEntries(P.topological_order.map((n,i)=>[n,i]));let e=0,good=true;
 for(const r of rows){ok("graph imports "+r.module,JSON.stringify(P.graph[r.module].filter(x=>x.startsWith("P196.")))===JSON.stringify(r.imports.filter(x=>x.startsWith("P196."))));for(const d of r.imports)if(d.startsWith("P196.")){e++;good&&=d in pos&&pos[d]<pos[r.module];}}
 ok("ordered complete DAG",good&&e===210&&new Set(P.topological_order).size===139&&rows.length===139);
 let joins=0;for(const [path,old]of Object.entries(O.input_files)){
  const m=path.match(/\/(P196\/.*?)\.(lean|olean)$/);if(!m)continue;
  const module=m[1].replaceAll("/",".");const row=P.providers[module];const found=row&&(m[2]==="lean"?row.source:row.object);
  ok("original context identity "+module+"."+m[2],!!found&&same(old,found));joins++;
 }
 ok("all268 original input pairs",joins===268);
 const seven=P.providers["P196.Actual196SixteenTenSevenObstruction"];
 ok("accepted original source and object",same(seven.source,R.target.source)&&same(seven.object,R.object));
 ok("original three gates",R.status==="PASSED"&&R.stages.length===3&&R.stages.every(x=>x.exit_code===0&&x.status==="passed"&&!x.wall_timeout));
 ok("original integrity qualification",R.same_object_unchanged&&R.input_files_unchanged&&R.terminal_identity_errors.length===0);
 ok("original allowed axioms",Object.values(R.build_axioms).concat(Object.values(R.imported_axioms)).every(a=>JSON.stringify(a)===JSON.stringify(["propext","Classical.choice","Quot.sound"])));
 for(const stage of R.stages)ok("original log "+stage.name,same(I.files["log_"+stage.name].pin,stage.log_pin));
 for(const n of["below_base_growing_impossible","two_one_five_growing_impossible"]){
  ok("private supplier "+n,getDecl(I.files.mode.body,n).startsWith("private theorem "+n)&&S.includes("reuse16105Mode["+n+"]"));
 }
 ok("private binding identities",S.includes("P196.Actual196SixteenTenSevenObstruction")&&S.includes("Actual196SixteenTenSevenObstruction")&&S.includes("Lean.mkPrivateNameCore"));
 ok("width before growing interior3",S.includes("have roomK : 4≤K := by omega")&&S.includes("have width : K+1=n")&&S.includes("q K 3 ad"));
 ok("first cap derives twelve bound",getDecl(S,"actual_one_zero_twelve_fourth_upper").includes("growing_output_bounds\n    2 0 v")&&getDecl(S,"actual_one_zero_twelve_fourth_upper").includes("exact bound.2"));
 ok("same actual predecessor used",S.includes("(t-1) n (q 3) e room canE sourceFour")&&S.includes("(t-1) n e room canE sourceThree"));
 const ng=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 const inv=ys=>{let states=[{q:[],l:0,h:0}];for(const y of ys){const next=[];for(const s of states)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,s.l,s.h,y,a,b))next.push({q:[...s.q,x],l:a,h:b});states=next;}return states;};
 const triples=[[[16,10,5],[8,5,2],0,1],[[8,5,2],[4,2,11],1,0],[[4,2,11],[2,1,5],0,1],[[2,1,5],[1,0,12],1,1]];
 for(const [ys,w,l,h]of triples){const r=inv(ys);ok("independent NG "+ys.join(","),r.length===1&&JSON.stringify(r[0])===JSON.stringify({q:w,l,h}));}
 let bad=[],largeFailures=[];
 for(let x=0;x<19;x++)for(let b=0;b<2;b++)for(let a=0;a<2;a++)for(let y=9;y<=18;y++)if(x<=12&&ng(x,1,1,y,a,b))bad.push([x,b,a,y]);
 for(let x=0;x<9;x++)for(let b=0;b<2;b++)if(1===Math.floor((x+b)/10))largeFailures.push([x,b]);
 ok("fourth>=9 impossible with source<=12",bad.length===0);ok("reflected1 forces next>=9",largeFailures.length===0);
 const first=[];for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(0===(x+1)%10+(10+z)%10)first.push([x,z]);
 ok("growing 1,0 forces9 andfar0",JSON.stringify(first)===JSON.stringify([[9,0]]));
 const second=[];for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(0===Math.floor((9+z)/10)&&12===(x+1)%10+(9+z)%10)for(let w=0;w<2;w++)if(z===Math.floor((x+w)/10))second.push([x,z,w]);
 ok("growing third12 forces2",second.length===2&&second.every(r=>r[0]===2&&r[1]===0));
 const fourth=[];for(let x=0;x<19;x++)for(let z=0;z<2;z++)for(let w=0;w<2;w++)if(z===Math.floor((x+w)/10))fourth.push(x%10+(2+z)%10);
 ok("growing fourth upper12",Math.max(...fourth)===12);
 return{schema:"p196-root-distinct-b8-16105-peer-v1",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,original_context_pairs:joins,local_checked:9,qualification:"Independent source/API/mathematical review; no Lean invocation or original proof replay."};
};