function check430(I,pins){
 const z=JSON.parse(I.HELPERS),H=Function(z.H)(),E=Function(z.E+";return {apiDecl,binderArgs};")(),R=Function(z.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(z.X+";return assertionBlocks;")();
 const api=JSON.parse(I.API),cs=JSON.parse(I.CONTRACTS),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>R.maskLeanPreservingLength(String(s)).replace(/\s+/g," ").trim(),compact=s=>norm(s).replace(/\s/g,"");
 const ok=(name,pass)=>checks.push({name,pass:!!pass});
 const bySha={};for(const[k,b]of Object.entries(I)){if(pins[k]){ok("identity:"+k,eq(H.ident(b),pins[k]));bySha[pins[k].git_blob]=b;}}
 for(const d of cs.own){
  const a=E.apiDecl(I.SOURCE,d.name),b=[...api.public,...api.private].find(x=>x.name===d.name);
  for(const f of["header","binders","type","body","declaration"])ok("own:"+d.name+":"+f,a[f]===d[f]&&norm(a[f])===norm(b[f]));
  ok("own:"+d.name+":args",eq(a.args,b.args)&&a.arity===b.arity);
  ok("own:"+d.name+":owner",b.owner===pins.SOURCE.git_blob&&a.qualified===b.qualified);
 }
 for(const d of cs.used){
  const a=E.apiDecl(bySha[d.owner],d.name),b=api.used_public.find(x=>x.qualified===d.qualified);
  ok("used:"+d.qualified+":owner",eq(H.ident(bySha[d.owner]),d.owner_identity)&&b.owner===d.owner);
  for(const f of["header","binders","type","body","declaration"])ok("used:"+d.qualified+":"+f,a[f]===d[f]&&norm(a[f])===norm(b[f]));
  ok("used:"+d.qualified+":args",eq(a.args,b.args)&&a.arity===b.arity&&a.qualified===b.qualified);
 }
 const d=name=>E.apiDecl(I.SOURCE,name),parent=name=>E.apiDecl(I.PARENT_SOURCE,name),cluster=name=>E.apiDecl(I.CLUSTER_SOURCE,name);
 function audit(s){const bs=X(s),qs=[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);return bs.map((b,i)=>{let t=b.slice(7).trim(),n=R.topBoundary(t,"colon");const binders=t.slice(0,n).trim();t=t.slice(n+1).trim();n=R.topBoundary(t,"assign");return{block:b,query:qs[i],binders,args:E.binderArgs(binders),type:t.slice(0,n).trim(),proof:t.slice(n+2).trim()};});}
 const full=audit(I.FULL),pub=audit(I.PUBLIC),cl=audit(I.CLUSTER_FULL),pa=audit(I.PARENT_FULL);
 const cm=Object.fromEntries(cl.map(a=>[a.query,a])),tail=pa.filter(a=>!cm[a.query]),dups=pa.filter(a=>cm[a.query]),expected=[...cl,...tail,...pub];
 const inventory=a=>({queries:a.length,arguments:a.reduce((n,x)=>n+x.args.length,0),bodies:a.filter(x=>/\brfl\b|\bconstructor\b/.test(x.proof)).length});
 ok("public:inventory",eq(inventory(pub),{queries:6,arguments:86,bodies:3}));ok("full:inventory",eq(inventory(full),{queries:412,arguments:4056,bodies:232}));
 ok("cluster:inventory",eq(inventory(cl),{queries:386,arguments:3675,bodies:219}));ok("parent:inventory",eq(inventory(pa),{queries:358,arguments:3289,bodies:199}));
 ok("union:counts",tail.length===20&&dups.length===338&&expected.length===412);
 ok("union:queries-unique",new Set(full.map(a=>a.query)).size===412);
 for(const a of dups)ok("duplicate:"+a.query,a.block===cm[a.query].block);
 for(let i=0;i<expected.length;i++)for(const f of["block","query","binders","type","proof"])ok("retained:"+i+":"+f,full[i][f]===expected[i][f]);
 const extra=cs.extra_supply_contract,extraOwner=E.apiDecl(I.CARRY_OWNER,extra.name);
 ok("carry-data:whole",extraOwner.declaration===extra.declaration&&extra.owner===pins.CARRY_OWNER.git_blob);
 for(const a of [...api.public,...cs.used,extra]){
  const b=full.find(b=>b.query===a.qualified),app=a.qualified+" "+a.args.join(" ");
  ok("audit:present:"+a.qualified,!!b);if(!b)continue;
  ok("audit:binders:"+a.qualified,norm(b.binders)===norm(a.binders)&&eq(b.args,a.args));
  ok("audit:type:"+a.qualified,norm(b.type)===norm(a.kind==="theorem"?a.type:app+(a.type==="Prop"?" ↔ ":" = ")+"("+a.body+")"));
  ok("audit:application:"+a.qualified,a.kind==="theorem"?norm(b.proof)===norm("by exact "+app):/\brfl\b|\bconstructor\b/.test(b.proof));
 }
 const pc=api.primitive_carry,foundation=bySha[pc.source.git_blob];
 ok("carry:source",eq(H.ident(foundation),pc.source));ok("carry:owner",pc.qualified==="DecimalDigits.carry");
 ok("carry:whole",foundation.slice(pc.offset,pc.offset+pc.declaration.length)===pc.declaration&&eq(H.ident(pc.declaration),pc.identity));
 ok("carry:audit",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
 ok("entry:current-owner",api.selected_entry_owner.current.git_blob==="32e190756b755826b57422246af4c528bd66edca");
 ok("entry:definition-equality",E.apiDecl(bySha[api.selected_entry_owner.current.git_blob],"EightEntrySystem").declaration===E.apiDecl(I.HISTORICAL_ENTRY,"EightEntrySystem").declaration);
 ok("center:literal",d("supplied_exit_center_bound").declaration===parent("supplied_exit_center_bound").declaration);
 const span=cs.donor_span;
 ok("h4-copy:source-identities",eq(span.cluster_source,pins.CLUSTER_SOURCE)&&eq(span.source,pins.SOURCE));
 ok("h4-copy:literal-span",I.CLUSTER_SOURCE.slice(span.offset_utf16,span.end_utf16).trimEnd()===span.original);
 const adapted=span.original.split("\n").map((x,i)=>i===0?x:x.startsWith("    ")?x.slice(4):x).join("\n");
 const mark="rcases data.2.2 with firstLow | flat | long",h4=d("supplied_h4_edge").declaration;
 ok("h4-copy:indent-only",adapted===span.adapted&&adapted===span.target&&h4.slice(h4.indexOf(mark)).trimEnd()===adapted);
 function strip(s){s=s.trim();while(s[0]==="("){let depth=0,end=-1;for(let k=0;k<s.length;k++){if(s[k]==="(")depth++;else if(s[k]===")"){depth--;if(depth===0){end=k;break;}}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function splitAnd(s){s=strip(s);let p=0,b=0,c=0;for(let k=0;k<s.length;k++){const x=s[k];if(x==="(")p++;else if(x===")")p--;else if(x==="[")b++;else if(x==="]")b--;else if(x==="{")c++;else if(x==="}")c--;else if(x==="∧"&&p===0&&b===0&&c===0)return[s.slice(0,k).trim(),s.slice(k+1).trim()];}return[s];}
 const raw=d("seventeen_cluster_attachment"),old=parent("seventeen_fifteen_resolved_h_departures"),pair=splitAnd(raw.type);
 ok("raw17:binders-literal",raw.binders===old.binders);ok("raw17:arguments",raw.arity===17&&eq(raw.args,old.args));
 ok("raw17:whole-parent-first",pair.length===2&&compact(strip(pair[0]))===compact(strip(old.type)));
 ok("raw17:parent-once",(raw.body.match(/\bhave retained := seventeen_fifteen_resolved_h_departures\b/g)||[]).length===1);
 ok("raw17:system-path",raw.body.includes("have system := old.1.1.1"));
 ok("raw17:actual-carry-data",extraOwner.body.startsWith("EightEntrySystem L W P a r u v q h p g ∧"));
 ok("raw17:original-room",raw.body.indexOf("have center := supplied_exit_center_bound")<raw.body.indexOf("have room : 3 + k < W"));
 ok("raw17:genuine15",raw.body.includes("intro qFifteen aNine")&&raw.body.includes("selected.1 qFifteen aNine")&&raw.body.includes("u v 8 (3 + k)"));
 ok("raw17:six-arm",raw.body.includes("selected.2.1 ten count positive bounded walk six")&&raw.body.includes("(7 + 2 * count + 2) (3 + k)"));
 ok("raw17:fifteen-arm",raw.body.includes("(selected.2.2 ten)"));
 const same=d("resolved_h_cluster_same_count");
 ok("same:19-binders",same.arity===19&&same.args.join(" ")==="W P q h p g u v i j ctx hu hv cu cv uv vq room old");
 ok("same:selected-once",(same.body.match(/rcases old\.2 with/g)||[]).length===1);
 ok("same:selected-fields",same.body.includes("⟨selected, positive, bounded, walk, lastStep, alternatives⟩"));
 ok("same:initial-walk",same.body.includes("using walk 0 positive"));
 ok("same:old-exit-before",same.body.includes("have exited := old.1.1.1")&&same.body.includes("have before := old.1.1.2.1"));
 ok("same:first-selected-edge",same.body.includes("⟨selected, positive, bounded, walk, lastStep, selectedOutcome, rfl⟩"));
 ok("same:complete-record-first",d("ResolvedHClusterData").body.startsWith("ResolvedHExitData W P q h p g u v i j ∧\n  ClusterResolutionData W P q h p g u v i j ∧"));
 ok("same:path1",d("ResolvedHClusterData").body.includes("path 1 = i + selected"));
 ok("same:saved-witnesses",same.body.includes("selected, ⟨positive, bounded, walk, lastStep, alternatives⟩"));
 ok("same:cluster-tail-only",(same.body.match(/\bcluster_to_classified_terminal W/g)||[]).length===1&&same.body.includes("t j\n              ctx hu hv cu cv uv vq"));
 ok("same:no-prefix-reconstruction",!/\b(reversed_h_to_existing_exit|h_four_departure_transport|h_six_departure_to_same_exit)\b/.test(same.body));
 ok("same:H6-direct",same.body.includes("⟨departure, six, same.symm, following, rfl⟩")&&same.body.includes("⟨i + selected, same.symm, following⟩"));
 ok("same:before-restriction",same.body.includes("exact before x (by omega) hi")&&same.body.includes("exact beforeCurrent x (by omega) hi"));
 const pre=d("prepend_supplied_edge");
 ok("prepend:full-edge",pre.binders.includes("(edge : ClusterEdgeAt W P q h p g u v i t j)"));
 ok("prepend:strict-bounds",pre.body.includes("have advance := edge.1")&&pre.body.includes("have cap := edge.2.1"));
 ok("prepend:positive-tail",pre.body.includes("count + 1, extended, by omega, by omega"));
 ok("prepend:path0",pre.body.includes("| 0 => i")&&pre.body.includes("| n + 1 => path n"));
 ok("prepend:path1",pre.body.includes("change path 0 = t")&&pre.body.includes("exact walk.1"));
 ok("prepend:all-edges",pre.body.includes("exact walk.2 n (by omega)"));
 ok("prepend:terminal",pre.body.includes("change ClusterTerminalAt W P q h p g u v (path count) j"));
 const fif=d("fifteen_cluster_attachment");
 ok("fifteen:old-first",fif.body.includes("refine ⟨old, ?_⟩"));ok("fifteen:original-witnesses",fif.body.includes("obtain ⟨m, n, departure, outcome⟩ := old count positive bounded walk fifteen"));
 ok("fifteen:low-preserved",fif.body.includes("exact Or.inl low"));ok("fifteen:following-preserved",fif.body.includes("⟨strict, following, state,")&&fif.body.includes("(i + 2 * count + 1) j"));
 ok("source:imports",eq([...I.SOURCE.matchAll(/^import (\S+)/gm)].map(m=>m[1]),api.direct_imports.map(x=>x.module)));
 ok("source:options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ok("source:no-unsupported-additions",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
 const ns="open "+api.module.replace(/^P196\./,"");ok("audit:namespace-public",I.PUBLIC.indexOf(ns)<I.PUBLIC.indexOf("example"));
 ok("audit:namespace-full",I.FULL.includes(ns));
 const parentPeer=JSON.parse(I.PARENT_PEER),parentReceipt=JSON.parse(I.PARENT_PEER_RECEIPT),clusterPeer=JSON.parse(I.CLUSTER_PEER),clusterReceipt=JSON.parse(I.CLUSTER_PEER_RECEIPT);
 ok("parent-peer:selection",eq(parentPeer.selected.SOURCE,pins.PARENT_SOURCE));ok("parent-peer:receipt",eq(parentReceipt.complete,pins.PARENT_PEER)&&eq(parentReceipt.decision,parentPeer.decision));
 for(const m of parentPeer.members)ok("parent-peer:member:"+m.path,eq(H.ident(m.body),m.identity));
 ok("cluster-peer:selection",eq(clusterPeer.selected.source,pins.CLUSTER_SOURCE));ok("cluster-peer:receipt",eq(clusterReceipt.decision,pins.CLUSTER_PEER)&&eq(clusterReceipt.selected.source,pins.CLUSTER_SOURCE));
 ok("execution:author-zero",Object.values(api.execution).every(x=>x===0));
 const failures=checks.filter(x=>!x.pass);return{schema:"P196.R430.IndependentCheckReport.v1",status:failures.length?"FAIL_SOURCE_DATA_CHECKS":"PASS_SOURCE_DATA_CHECKS_UNCOMPILED",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,results:checks,execution:{native:0,host:0,provider:0,ref:0,enumeration:0,lean_parser:0}};
}
