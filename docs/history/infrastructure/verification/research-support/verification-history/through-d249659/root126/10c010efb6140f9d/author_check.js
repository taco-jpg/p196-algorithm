function check(I,sha256) {
 const C=[];const ck=(name,pass,detail={})=>C.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
 const S=I.source,A=I.audit,P=I.plan,B=I.basePlan;
 ck("exact source pin",bytes(S)===P.target.source.bytes&&sha256(S)===P.target.source.sha256);
 ck("exact audit pin",bytes(A)===P.target.audit.bytes&&sha256(A)===P.target.audit.sha256);
 ck("all151 accepted rows literal",eq(P.providers,B.providers));
 ck("all authority bindings literal",eq(P.provider_bindings,B.provider_bindings)&&eq(P.authority_tables,B.authority_tables));
 ck("same direct imports",eq(P.target.imports,B.target.imports));
 ck("one public endpoint",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["actual_sixteen_seventeen_thirteen_fourth_ge_five"]));
 ck("full intended imported type",/#check \(@Direct196Overflow\.BSixteenSeventeenThirteenFourthBound\.actual_sixteen_seventeen_thirteen_fourth_ge_five :\s*∀ \(t n v : Nat\) \(d : Nat → Nat\),\s*Canonical \(orbit 196 t\) d n →\s*wordPrefix \(columnSum d n\) 4=\[16,17,13,v\] →\s*5≤v\)/.test(A));
 ck("axiom endpoints",S.match(/^#print axioms /gm)?.length===1&&A.match(/^#print axioms /gm)?.length===1);
 ck("no holes or new axioms",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 ck("three SAME actual NG descents",S.match(/:=\s*\n\s*actual_nongrowing_four_relation/g)?.length===3);
 ck("existing CP162 terminal reused",S.includes("accepted161713High[actual_five_family_two_two_four_two_impossible]"));
 ck("own-width unequal reflection",16!==13&&17!==13);
 ck("both exact growing guards",16>=11&&[4,5].every(E=>1<=8&&8<=8&&E+1<8));
 function inv(vals){let ss=[{xs:[],lo:0,hi:0}];for(const y of vals){const out=[];for(const s of ss)for(let x=0;x<=18;x++)for(let z=0;z<2;z++)if(Math.floor((x+z)/10)===s.hi&&(x+s.lo)%10+(x+z)%10===y)out.push({xs:[...s.xs,x],lo:Math.floor((x+s.lo)/10),hi:z});ss=out;}return ss;}
 const specs=[
 {prefix:[16,17,13],lo:0,hi:4,expected:[8,8,16],outLo:9,outHi:11},
 {prefix:[8,8,16],lo:9,hi:11,expected:[4,4,8],outLo:4,outHi:5},
 {prefix:[4,4,8],lo:4,hi:5,expected:[2,2,4],outLo:2,outHi:2}];
 const tables=[];for(const c of specs){const rows=[],errors=[];for(let y=c.lo;y<=c.hi;y++)for(const s of inv([...c.prefix,y])){rows.push({y,...s});if(!eq(s.xs.slice(0,3),c.expected)||s.xs[3]<c.outLo||s.xs[3]>c.outHi)errors.push({y,...s});}ck("complete scalar interval "+c.prefix.join(","),!errors.length&&rows.length>0,{matches:rows.length,errors});tables.push({...c,rows});}
 const live9=inv([16,17,13,9]),live14=inv([8,8,16,14]);
 ck("v9 boundary remains",live9.some(s=>eq(s.xs,[8,8,16,14]))&&live14.some(s=>eq(s.xs,[4,4,8,7]))&&!(7+1<8));
 ck("source-only151 accepted plus target",P.accepted_provider_count===151&&P.pending_provider_count===0&&P.p196_graph_nodes===152&&P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.target.object===null);
 return {schema:"p196.b161713.author-static-scalar.v1",status:C.every(c=>c.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"FINDINGS",checks:C,passed:C.filter(c=>c.pass).length,failures:C.filter(c=>!c.pass),tables,live9,live14,native_actions:0,provider_rebuilds:0,provider_replays:0,qualification:"Author static/scalar checks only; no Lean elaboration or kernel acceptance."};
}
