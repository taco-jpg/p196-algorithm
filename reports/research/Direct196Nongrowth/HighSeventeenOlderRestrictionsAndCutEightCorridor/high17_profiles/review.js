function reviewHigh17Profiles(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[];function yes(id,x,detail){if(!x)throw Error(id);checks.push({id,pass:true,detail});}
 for(const d of input.dependencies){U.exactPin(d.raw,d.pin,d.role);yes("pin:"+d.role,true,d.pin);}
 const s=U.signature(input.source,"high_seventeen_zero_following_profiles");
 const p=U.signature(input.parent,"high_matched_adjacent_following_restrictions");
 yes("full28",s.names.length===28,s.names);
 yes("unchanged-parent27",JSON.stringify(s.names.slice(0,27))===JSON.stringify(p.names),p.names);
 yes("unchanged-parent-binders",s.binderText.startsWith(p.binderText),null);
 yes("only-new-branch",s.names[27]==="hSeventeen"&&s.groups.at(-1)==="(hSeventeen : f 7=17)",s.groups.at(-1));
 yes("full-applied-audit",input.audit.includes("."+s.names.join(" "))===false&&input.audit.includes("high_seventeen_zero_following_profiles "+s.names.join(" ")),null);
 yes("audit-same-type",input.audit.includes("example"+s.binderText+" : "+s.returnType+" := by"),null);
 yes("parent-not-reproved",input.source.includes("GroupThreeHighMatchedFollowing.high_matched_seventeen_following_zero"),null);
 yes("literal-carry-prelude",input.source.includes(input.prelude),H.textPin(input.prelude));
 yes("no-proof-placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(input.source),null);
 yes("one-print",input.source.split("#print axioms high_seventeen_zero_following_profiles").length===2,null);
 const proj=JSON.parse(input.projection);let seen=0;const counts=[0,0,0];
 for(const g of proj.groups)for(const r of g.records){
  const [m,k,j,c,b]=["M","K","J","C","B"].map(x=>r[x]);
  const a=k[0]===9&&j[0]===9&&c[0]===9&&b[0]===9&&[6,15].includes(m[0])&&k[3]===0&&j[3]===1&&c[3]===0&&b[3]===1&&k[6]===1&&j[6]===0&&c[6]===1&&b[6]===1;
  const d=k[0]===12&&j[0]===4&&c[0]===9&&b[0]===9&&[9,18].includes(m[0])&&k[1]===9&&j[1]===9&&c[1]===18&&[0,9].includes(m[1])&&(m[0]!==9||(r.m7===3&&m[1]===0))&&r.F[2]>=13&&r.F[2]<=16;
  const e=k[0]===13&&j[0]===6&&c[0]===14&&b[0]===9&&r.m7===3&&m[0]===9&&m[1]===18&&k[1]===8&&k[6]===0&&j[6]===1&&c[6]===1&&b[6]===1;
  yes("saved-row:"+seen,r.F[0]===17&&r.F[1]===0&&(a||d||e),{case:a?0:d?1:2});
  counts[a?0:d?1:2]++;seen++;
 }
 yes("all382-saved-rows",seen===382,counts);
 return {schema:"p196-high17-zero-profile-author-review-v1",status:"SOURCE_ONLY_UNCOMPILED",checks_count:checks.length,checks,profiles:counts,source:H.textPin(input.source),audit:H.textPin(input.audit),full_interface:{name:"high_seventeen_zero_following_profiles",arity:s.names.length,arguments:s.names,header:s.header,return_type:s.returnType},qualification:"Author structural/type review plus consistency with the previously saved382-row necessary local projection. No old producer or new census executed. This is not Lean compilation or finite/actual realization.",old_producer_runs:0,new_census_runs:0,native_stages:0,host_commands:0};
}
