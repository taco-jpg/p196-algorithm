function siblingQualificationPeer(I,H){
 const C=[],ck=(n,v)=>{C.push({name:n,passed:!!v});if(!v)throw Error(n);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const specs={
 "6267":{parent:"BOneTenElevenOneReturn",open:"open BOneTenElevenOneReturn (OneTenElevenOneEarlierAt previous_one_ten_eleven_one)\n",names:["OneTenElevenOneEarlierAt","previous_one_ten_eleven_one"],theorems:3,defs:2},
 "12412":{parent:"BSixTwoSixSevenReturn",open:"open BSixTwoSixSevenReturn (SixTwoSixSevenEarlierAt previous_six_two_six_seven)\n",names:["SixTwoSixSevenEarlierAt","previous_six_two_six_seven"],theorems:2,defs:1},
 "5959":{parent:"BFiveNineFiveNineReturn",open:"open BFiveNineFiveNineReturn\n",names:["FiveNineFiveNineIncomingAt","FiveNineFiveNineEarlierAt","previous_five_nine_five_nine"],theorems:3,defs:1}};
 const s=specs[I.short],fq=n=>"_root_.Direct196Overflow."+s.parent+"."+n;
 const norm=x=>s.names.reduce((t,n)=>t.split(fq(n)).join(n),x);
 for(const k of ["source","audit"]){
  const a=I.original[k],b=I.selected[k];ck(k+" original pin",H(a)===I.delta.source_audit_edits.find(x=>x.file===k).original.sha256);ck(k+" selected pin",H(b)===I.delta.source_audit_edits.find(x=>x.file===k).selected.sha256);
  ck(k+" exactly one removable open",a.split(s.open).length===2);
  let expected=a.replace(s.open,"");for(const n of s.names)expected=expected.replace(new RegExp("\\b"+n+"\\b","g"),fq(n));
  ck(k+" independent exact forward delta",expected===b);const index=a.indexOf(s.open),bare=norm(b);ck(k+" independent exact inverse delta",bare.slice(0,index)+s.open+bare.slice(index)===a);
  ck(k+" no new holes",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(b));
  ck(k+" no bare parent open",!b.includes(s.open));ck(k+" all remaining bytes literal",norm(b)===a.replace(s.open,""));
 }
 const a=JSON.parse(I.original.plan),b=JSON.parse(I.selected.plan),m=I.module;
 const ta=a.target||a.targets[m],tb=b.target||b.targets[m];const joined=JSON.parse(JSON.stringify(a));const tj=joined.target||joined.targets[m];tj.source=tb.source;tj.audit=tb.audit;
 ck("only target source and audit pins changed",eq(joined,b));ck("all graph edges literal",eq(a.graph,b.graph));ck("topological order literal",eq(a.topological_order,b.topological_order));
 ck("accepted provider rows literal",eq(a.accepted_providers||a.providers,b.accepted_providers||b.providers));ck("pending provider rows and statuses literal",eq(a.pending_providers,b.pending_providers));ck("target full theorem count",(tb.full_theorem_assertions??tb.theorem_endpoints?.length)===s.theorems);ck("target predicate count",(tb.definition_body_assertions??tb.definition_endpoints?.length)===s.defs);
 ck("public theorem declarations preserved",Array.from(I.selected.source.matchAll(/^theorem ([\w]+)/gm)).length===s.theorems);
 ck("public predicate declarations preserved",Array.from(I.selected.source.matchAll(/^def ([\w]+)/gm)).length===s.defs);
 const r=JSON.parse(I.original.peer);ck("original whole peer remains zero failures",(r.failed??r.failure_count)===0);
 return {short:I.short,module:m,status:"NARROW_DELTA_PASS_NATIVE_PENDING",checks:C,passed:C.length,failed:0,source:H(I.selected.source),audit:H(I.selected.audit),plan:H(I.selected.plan),original_peer_check_count:r.passed??r.check_count,native_actions:0};
}
