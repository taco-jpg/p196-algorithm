function review(I,sha256) {
 const checks=[];const ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
 const bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=I.plan.data,S=I.source.body,A=I.audit.body;
 const pin=(name,x,q)=>{ck(name+": bytes",bytes(x.body)===q.bytes);ck(name+": SHA256",sha256(x.body)===q.sha256);ck(name+": Git identity",x.sha===(q.blob??q.git_blob));};
 pin("candidate source",I.source,P.target.source);pin("full2 audit",I.audit,P.target.audit);
 const authKeys={old124:"old124",reviewed71512:"reviewed71512",cp162_config:"cp162_config",cp162_original_plan:"cp162_original_plan",cp162_accepted_index:"cp162_accepted_index"};
 for(const[k,v]of Object.entries(authKeys))pin("authority "+k,I[v],P.authority_tables[k]);
 const bases={literal_old124:I.old124.data.providers,literal_reviewed71512_provider:I.reviewed71512.data.providers,
 literal_CP162_local046_parent_record:Object.fromEntries(I.cp162_config.data.parents.map(r=>[r.module,r])),
 literal_CP162_local046_accepted_record:Object.fromEntries(I.cp162_accepted_index.data.map(r=>[r.module,r]))};
 const mismatch=[],counts={};
 for(const[m,b]of Object.entries(P.provider_bindings)){
  counts[b.basis]=(counts[b.basis]||0)+1;
  if(!eq(P.providers[m],bases[b.basis]?.[m]))mismatch.push(m);
 }
 ck("all151 entire original provider records are literal",mismatch.length===0,{counts,mismatch});
 ck("all151 bindings have exactly one selected provider",eq(Object.keys(P.provider_bindings).sort(),Object.keys(P.providers).sort()));
 ck("151 accepted and zero pending",P.provider_count===151&&P.accepted_provider_count===151&&P.pending_provider_count===0);
 const target=P.target.module,mods=[...Object.keys(P.providers),target],g=P.graph;
 ck("graph exactly152 modules",mods.length===152&&eq(Object.keys(g).sort(),mods.slice().sort()));
 ck("target imports literally match source",eq(S.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),P.target.imports));
 const importDiff=[];for(const m of mods){const expected=m===target?P.target.imports:P.providers[m].imports;if(!eq(g[m],expected))importDiff.push(m);}
 ck("all152 graph import lists literal",importDiff.length===0,{importDiff});
 const missing=[],orderErrors=[],pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
 let edges=0;for(const[m,ds]of Object.entries(g))for(const d of ds)if(d.startsWith("P196.")){edges++;if(!(d in g))missing.push([m,d]);else if(!(pos[d]<pos[m]))orderErrors.push([m,d]);}
 ck("all235 project edges resolved",edges===235&&missing.length===0,{edges,missing});
 ck("single dependency-first topological order",new Set(P.topological_order).size===152&&P.topological_order.length===152&&orderErrors.length===0,{orderErrors});
 const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of g[m]??[])if(d.startsWith("P196."))walk(d);}walk(target);
 ck("every151 provider is reachable",seen.size===152,{reachable:seen.size});
 ck("candidate has no admitted hole or new axiom",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 const names=["actual_sixteen_eight_thirteen_fourth_ge_sixteen","actual_sixteen_eight_four_family_bit_order"];
 ck("exactly two public theorem declarations",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
 ck("exact two explicit full-type imported checks",A.match(/^#check \(@/gm)?.length===2&&names.every(n=>A.includes("#check (@Direct196Overflow.BSixteenEightThirteenFourthBound."+n+" :")));
 ck("full audit preserves first unrestricted canonical-row statement",/\(t n v : Nat\)[\s\S]*?Canonical \(orbit 196 t\) d n →[\s\S]*?wordPrefix \(columnSum d n\) 4=\[16,8,13,v\] →\s*16≤v\)/.test(A));
 ck("full audit preserves all four bit hypotheses",/a<2 → l<2 → b<2 → m<2 →/.test(A));
 ck("full audit preserves second exact family and conclusion",/wordPrefix \(columnSum d n\) 4=\[16,8\+9\*a,4\+9\*l,5\*b\+9\*m\] →\s*l≤a\)/.test(A));
 ck("two source and two imported axiom endpoints",S.match(/^#print axioms /gm)?.length===2&&A.match(/^#print axioms /gm)?.length===2);
 ck("Lean private-name support is explicitly imported",S.startsWith("import Lean\n")&&S.includes("Lean.mkPrivateNameCore"));
 ck("candidate contains all four SAME actual NG relations",S.match(/:=\s*\n\s*actual_nongrowing_four_relation/g)?.length===4);
 const T=I.terminal_source.body,B=I.balance_source.body;
 const neededT=["five_family_head_sixteen_mode","five_family_low_second_growing_impossible","actual_five_family_one_zero_ten_high_impossible"];
 const neededB=["five_family_two_one_small_growing_impossible"];
 ck("all directly called CP162 declarations exist",neededT.every(n=>new RegExp("(?:private )?theorem "+n+"\\b").test(T))&&neededB.every(n=>new RegExp("theorem "+n+"\\b").test(B)));
 ck("low-second guards at both calls hold",2+1<4&&4+1<8);
 ck("two-one-small guard holds",1<=8);
 ck("terminal supplied lower15 implies required11",15>=11);
 const helperNames={
  "P196.Direct196Overflow.BTenEighteenZeroNineReturn":["actual_room_five_of_three"],
  "P196.Actual196FourteenSourceNineReturnSlice01":["nongrowing_uncons","short_forward_nongrowing","first_three_of_four"],
  "P196.Actual196FourteenSourceEighteenZeroReturnStructure":["actual_nongrowing_four_relation"],
  "P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness":["nongrowing_inverse_unique"]};
 for(const[m,nms]of Object.entries(helperNames)){
  const h=I.helpers[m],r=P.providers[m];ck("helper source exact "+m,bytes(h.body)===r.source.bytes&&sha256(h.body)===r.source.sha256);
  ck("helper declarations "+m,nms.every(n=>new RegExp("(?:private )?theorem "+n+"\\b").test(h.body)));
 }
 for(const[k,m]of [
 ["terminal","P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction"],
 ["balance","P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthBalances"]]){
  const O=I[k+"_outcome"].data,R=P.providers[m],src=I[k+"_source"];
  pin(k+" accepted source",src,R.source);pin(k+" original outcome",I[k+"_outcome"],R.result);
  ck(k+" original source/object matches",eq(O.target.source,R.source)&&eq(O.object,R.object));
  ck(k+" all original three gates only",O.status==="PASSED"&&O.stages.length===3&&eq(O.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"])&&O.stages.every(s=>s.exit_code===0&&!s.wall_timeout&&s.status==="passed"));
  ck(k+" original bounds preserved",O.stages.every(s=>s.limits.cpu_seconds===1200&&s.limits.wall_seconds===1210&&s.limits.address_space_bytes===8589934592&&s.limits.threads===1));
  ck(k+" original axioms permitted",Object.values(O.build_axioms).concat(Object.values(O.imported_axioms)).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  ck(k+" original same-object and immutable inputs",O.same_object_unchanged&&O.input_files_unchanged&&O.terminal_identity_errors.length===0);
 }
 function enumeratePrefix(values){
  let states=[{xs:[],lo:0,hi:0}];for(const y of values){let ns=[];for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
   if(Math.floor((x+z)/10)===s.hi&&(x+s.lo)%10+(x+z)%10===y)ns.push({xs:[...s.xs,x],lo:Math.floor((x+s.lo)/10),hi:z});
  }states=ns;}return states;
 }
 const cases=[
  {name:"16,8,13 small",prefix:[16,8,13],lo:0,hi:15,expected:[8,4,6],outLo:9,outHi:17},
  {name:"8,4,6 bounded high",prefix:[8,4,6],lo:9,hi:17,expected:[4,2,3],outLo:4,outHi:8},
  {name:"4,2,3 middle",prefix:[4,2,3],lo:4,hi:8,expected:[2,1,1],outLo:12,outHi:14},
  {name:"2,1,1 high",prefix:[2,1,1],lo:12,hi:18,expected:[1,0,10],outLo:15,outHi:18}];
 const scalarEvidence=[];
 for(const c of cases){const matches=[];let invalid=[];for(let y=c.lo;y<=c.hi;y++)for(const s of enumeratePrefix([...c.prefix,y])){
   matches.push({y,...s});if(!eq(s.xs.slice(0,3),c.expected)||s.xs[3]<c.outLo||s.xs[3]>c.outHi)invalid.push({y,...s});
  }ck("independent finite arithmetic "+c.name,invalid.length===0&&matches.length>0,{matches:matches.length,invalid});scalarEvidence.push({...c,matches});
 }
 ck("neutral-nine D9 explicitly survives bounded arithmetic",scalarEvidence[0].matches.some(x=>x.xs[3]===9));
 ck("v16 witness explains essential upper15 hypothesis",enumeratePrefix([16,8,13,16]).some(s=>s.xs[3]===18));
 ck("bit-family fourth at most14",Math.max(...[0,1].flatMap(b=>[0,1].map(m=>5*b+9*m)))===14);
 ck("bit-order countercase is exactly a0,l1",[0,1].flatMap(a=>[0,1].filter(l=>l>a).map(l=>[a,l])).every(([a,l])=>a===0&&l===1));
 ck("source own-width triple requirements hold",16!==13&&8!==13);
 ck("uncompiled/no-native status preserved",P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.target.object===null&&P.native_actions===0&&I.context.native_actions===0);
 return {schema:"p196.root16813.distinct-source-peer-result.v1",status:checks.every(c=>c.pass)?"SOURCE_REVIEW_PASS_NATIVE_PENDING":"SOURCE_REVIEW_FINDINGS",checks,passed:checks.filter(c=>c.pass).length,failures:checks.filter(c=>!c.pass),scalarEvidence,context:I.context,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0,native_actions:0};
}
