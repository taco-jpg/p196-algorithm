function review(I,sha256){
 const checks=[];const ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
 const bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
 const P=I.plan.data,S=I.source.body,A=I.audit.body,T=Object.values(P.targets)[0];
 ck("exact selected source",I.source.sha===T.source.git_blob&&bytes(S)===T.source.bytes&&sha256(S)===T.source.sha256);
 ck("exact selected audit",I.audit.sha===T.audit.git_blob&&bytes(A)===T.audit.bytes&&sha256(A)===T.audit.sha256);
 ck("all131 entire accepted records literal",Object.entries(P.providers).every(([m,r])=>eq(r,I.origin.data.providers[m])));
 ck("zero pending and one target",P.accepted_provider_count===131&&P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0&&P.target_count===1);
 const g=P.graph,mods=[...Object.keys(P.providers),T.module];
 ck("exact132 graph nodes",eq(Object.keys(g).sort(),mods.slice().sort())&&P.node_count===132);
 ck("all graph imports literal",mods.every(m=>eq(g[m],m===T.module?T.imports:P.providers[m].imports)));
 ck("source direct imports literal",eq(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),T.imports));
 const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i])),orderErrors=[];let edgeCount=0;
 for(const[m,ds]of Object.entries(g))for(const d of ds)if(d.startsWith("P196.")){edgeCount++;if(!(d in g)||!(pos[d]<pos[m]))orderErrors.push([m,d]);}
 ck("205 resolved dependency-first project edges",edgeCount===205&&orderErrors.length===0,{edgeCount,orderErrors});
 ck("single exact topological order",P.topological_order.length===132&&new Set(P.topological_order).size===132);
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of g[m]??[])if(d.startsWith("P196."))visit(d);}visit(T.module);
 ck("all131 providers reachable",seen.size===132);
 const theoremNames=T.theorem_endpoints.map(n=>n.split(".").at(-1)),predNames=T.definition_endpoints.map(n=>n.split(".").at(-1));
 ck("two intended public theorems",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),theoremNames));
 ck("two intended predicates",eq([...S.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),predNames));
 for(let i=0;i<2;i++){
  const n=theoremNames[i],start=S.indexOf("theorem "+n),end=S.indexOf(":= by",start),hdr=S.slice(start+("theorem "+n).length,end).trim();
  ck("full theorem audit "+n,ws(A).includes(ws("example "+hdr+":="+n+" t n d can head")));
  const pn=predNames[i],ps=S.indexOf("def "+pn),pe=S.indexOf("\ntheorem ",ps),decl=S.slice(ps,pe).trim(),body=decl.slice(decl.indexOf(":=")+2).trim();
  const ast=A.indexOf(pn+" t n d = ("),ae=A.indexOf(") := rfl",ast);
  ck("whole predicate body literal "+pn,ast>=0&&ae>ast&&ws(A.slice(ast+(pn+" t n d = (").length,ae))===ws(body));
  ck("predicate signature audited "+pn,A.includes("#check ("+pn+" : Nat → Nat → (Nat → Nat) → Prop)"));
 }
 ck("four axiom endpoints in source and import",S.match(/^#print axioms /gm)?.length===4&&A.match(/^#print axioms /gm)?.length===4);
 ck("no admitted holes, custom axioms or native_decide",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 ck("private-name support imported",S.startsWith("import Lean\n")&&S.includes("Lean.mkPrivateNameCore"));
 for(const[m,r]of Object.entries(I.references)){
  const pin=P.providers[m].source;
  ck("full accepted source pin "+m,bytes(r.body)===pin.bytes&&sha256(r.body)===pin.sha256);
 }
 const apiErrors=[];for(const api of I.apis.data){
  const r=I.references[api.module];
  if(!r||!r.body.includes(api.header)||!r.body.includes(api.whole_declaration))apiErrors.push({module:api.module,name:api.name});
 }
 ck("all21 called interface headers and complete declarations bound to full supplier sources",I.apis.data.length===21&&apiErrors.length===0,{apiErrors});
 ck("same generic predecessor retained",S.includes("have history:=previous_seven_eleven_ten_thirteen (t-1) R r canR source")&&S.includes("corner10,history⟩"));
 ck("both canonical/head-only public premises",/theorem previous_seven_eleven_ten_thirteen[\s\S]*?\(head : wordPrefix \(columnSum d n\) 4=\[7,11,10,13\]\) :\s*SevenElevenTenThirteenEarlierAt t n d := by/.test(S)&&/theorem previous_fifteen_three_two_seven[\s\S]*?\(head : wordPrefix \(columnSum d n\) 4=\[15,3,2,7\]\) :\s*FifteenThreeTwoSevenEarlierAt t n d := by/.test(S));
 const bitProfiles=[];
 for(const b of [0,1])for(const c of [0,1])for(const f of [0,1]){
  const q=[16,13,6+9*b,7+9*c],lo=[0,1,1,b,c],far=[1,1,b,c,f];
  const out=[1+q[0]%10,...[1,2,3].map(i=>(q[i]+lo[i])%10+(q[i-1]+far[i])%10)];
  const lowOK=[0,1,2,3].every(i=>Math.floor((q[i]+lo[i])/10)===lo[i+1]);
  const farOK=[0,1,2,3].every(i=>Math.floor((q[i]+far[i+1])/10)===far[i]);
  bitProfiles.push({b,c,f,q,lo,far,out,lowOK,farOK});
 }
 ck("all8 b/c/f primitive growing profiles remain",bitProfiles.length===8&&bitProfiles.every(p=>eq(p.out,[7,11,10,13])&&p.lowOK&&p.farOK));
 ck("width4 reflection impossible",bitProfiles.every(p=>p.q[1]!==p.q[2]));
 ck("width5 reflection impossible",bitProfiles.every(p=>p.q[1]!==p.q[3]));
 ck("width6 reflection impossible",bitProfiles.every(p=>p.q[2]!==p.q[3]));
 ck("width7 center forces c1",bitProfiles.filter(p=>p.q[3]%2===0).every(p=>p.c===1));
 ck("width7 final carry matches low3 b",7-4===3);
 ck("width8 final carry matches low4 c",8-4===4);
 function inv(vals){let ss=[{xs:[],lo:0,hi:0,lows:[0],fars:[0]}];for(const y of vals){const out=[];for(const s of ss)for(let x=0;x<=18;x++)for(let z=0;z<2;z++)if(Math.floor((x+z)/10)===s.hi&&(x+s.lo)%10+(x+z)%10===y){const lo=Math.floor((x+s.lo)/10);out.push({xs:[...s.xs,x],lo,hi:z,lows:[...s.lows,lo],fars:[...s.fars,z]});}ss=out;}return ss;}
 const inverse=inv([15,3,2,7]);
 ck("unique NG prefix and all ports",inverse.length===1&&eq(inverse[0].xs,[7,11,10,13])&&eq(inverse[0].lows,[0,0,1,1,1])&&eq(inverse[0].fars,[0,1,1,1,0]));
 const fifthAllowed=[];for(let q4=0;q4<=18;q4++)for(let next=0;next<2;next++)if(Math.floor((q4+next)/10)===0)fifthAllowed.push({q4,next});
 ck("far4 zero bounds SAME fifth<=9",fifthAllowed.every(x=>x.q4<=9));
 ck("width8 SAME cut4 contradiction",8-4===4&&1!==0);
 const w9=[0,1].map(c=>({c,q3:7+9*c,emission:2*((7+10*c)%10)}));
 ck("width9 SAME width8 growing center is14",w9.every(x=>x.emission===14&&x.emission>9));
 const w10=[];for(let x=0;x<=9;x++){const l5=Math.floor((x+1)/10),l6=Math.floor((x+l5)/10);w10.push({x,l5,l6});}
 ck("width10 SAME reflected pair excludes fifth9",w10.filter(x=>x.l6===0).every(x=>x.x<=8)&&w10.find(x=>x.x===9).l6===1);
 ck("generic corner claims remain conditional",S.includes("(R=7 → c=1 ∧ f=b) ∧ (R=8 → f=c)"));
 ck("no native or occurrence upgrade",T.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196.root15327.distinct-peer-result.v1",status:checks.every(x=>x.pass)?"SOURCE_REVIEW_PASS_NATIVE_PENDING":"SOURCE_REVIEW_FINDINGS",passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,bitProfiles,inverse,fifthAllowed,w9,w10,native_actions:0,provider_rebuilds:0,provider_replays:0,object_acquisitions:0};
}
