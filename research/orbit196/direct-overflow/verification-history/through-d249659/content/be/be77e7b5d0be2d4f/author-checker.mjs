// sha256 must be the unchanged function from Git blob487bac0868405d2d2d877f370d70d1033ddeee31.
export function run(I,sha256) {
  const out=[],add=(name,pass)=>out.push({name,pass:!!pass});
  const S=I.source.body,A=I.audit.body,P=JSON.parse(I.plan_text),O=JSON.parse(I.literal_original_plan_text);
  const publicNames=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  add("four exact actual public endpoints",JSON.stringify(publicNames)===JSON.stringify(I.public_headers.map(x=>x.name))&&publicNames.length===4);
  add("one full named predicate",(S.match(/^def /gm)||[]).length===1&&S.includes("def NineNineTenEarlierAt"));
  add("all five full-type audit checks",(A.match(/^#check \(@/gm)||[]).length===5);
  add("entire predicate expansion literal",A.includes("("+I.predicate_body+") := rfl"));
  add("all five source and audit axiom prints",(S.match(/^#print axioms /gm)||[]).length===5&&(A.match(/^#print axioms /gm)||[]).length===5);
  add("all full public signatures audited",I.public_headers.every(x=>{const p=x.signature.lastIndexOf(":");return A.includes("∀ "+x.signature.slice(0,p).trim()+",\n    "+x.signature.slice(p+1).trim());}));
  add("no deferred proof or unverified axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S+"\n"+A));
  add("only core imported tactics",!/\bby_contra\b/.test(S)&&!S.includes("import Batteries"));
  add("124 literal accepted rows",Object.keys(P.providers).length===124&&Object.entries(P.providers).every(([m,r])=>JSON.stringify(r)===JSON.stringify(O.providers[m])));
  add("zero pending parent rows",Object.keys(P.pending_providers).length===0);
  const order=P.topological_order,idx=Object.fromEntries(order.map((m,i)=>[m,i]));
  add("125 unique nodes",order.length===125&&new Set(order).size===125&&Object.keys(P.graph).length===125);
  const edges=Object.entries(P.graph).flatMap(([m,a])=>a.filter(x=>x.startsWith("P196.")).map(x=>[m,x]));
  add("193 closed ordered project edges",edges.length===193&&edges.every(([m,x])=>x in idx&&idx[x]<idx[m]));
  add("standalone imports only Lean and accepted BTen",JSON.stringify(S.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import Lean","import P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
  add("all nine full supplier sources hash-match records",Object.keys(I.accepted_sources).length===9&&Object.entries(I.accepted_sources).every(([m,b])=>sha256(b)===P.providers[m].source.sha256));
  add("source and audit exact hashes",sha256(S)===P.targets[0].source.sha256&&sha256(A)===P.targets[0].audit.sha256);
  add("each four-head own width derives from accepted helper",(S.match(/accepted9910Ten\[actual_room_five_of_three\]/g)||[]).length===4);
  add("three actual NG relations retained",(S.match(/actual_nongrowing_four_relation t n/g)||[]).length===3);
  add("accepted terminal18 obstruction reused",S.includes("exact nongrowing_eighteen_upper_one_impossible"));
  add("accepted interior balance and output bounds reused",S.includes("growing_source_balance 4 6 1")&&S.includes("growing_output_bounds 6 z 1")&&S.includes("growing_output_bounds 9 1 0"));
  add("both retained e alternatives explicit",I.predicate_body.includes("e<2")&&I.predicate_body.includes("[4,9+5*e,15-e,1+4*b+10*e]"));
  add("complete actual next map and NoOverflow retained",I.predicate_body.includes("(∀ i,i<n → nextColumns")&&I.predicate_body.includes("NoOverflow [9,9,10,3+9*b]"));
  add("both original9910 row sets retained",I.original_local_profiles.results.some(x=>JSON.stringify(x.target)==="[9,9,10,3]"&&x.rows.length===4)&&I.original_local_profiles.results.some(x=>JSON.stringify(x.target)==="[9,9,10,12]"&&x.rows.length===2));
  return {schema:"p196.nine_nine_ten.ng_only.author_checks.v1",status:"SOURCE_ONLY_UNCOMPILED",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,native_actions:0,accepted_provider_replays:0,old_profile_recomputation:0,not_distinct_peer:true,hash_utility:"487bac0868405d2d2d877f370d70d1033ddeee31"};
}
