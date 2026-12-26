function checkRepair(I,U,G){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),d=I.delta;
for(const [n,s,p]of[["old source",I.old_source,d.source_before],["source",I.source,d.source_after],["audit",I.audit,d.audit]])ck(n+" exact pin",eq(pin(s),p));
ck("same audit",I.audit===I.old_audit);ck("one bounded proof",eq(d.changed_private_proofs,["growing_four_seven_third"]));
ck("forward unique",I.old_source.split(d.before).length===2);ck("inverse unique",I.source.split(d.after).length===2);
ck("whole forward",I.old_source.replace(d.before,d.after)===I.source);ck("whole inverse",I.source.replace(d.after,d.before)===I.old_source);
function declarations(s){const a=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return a.map((m,j)=>{const end=a[j+1]?.index??s.indexOf("#print axioms",m.index),body=s.slice(m.index,end<0?s.length:end).trimEnd();return{name:m[1],body,header:body.slice(0,body.indexOf(":="))};});}
const a=declarations(I.old_source),b=declarations(I.source);ck("eighteen declarations",a.length===18&&b.length===18);
a.forEach((x,j)=>{ck("header "+x.name,x.name===b[j].name&&x.header===b[j].header);if(x.name!=="growing_four_seven_third")ck("unchanged body "+x.name,x.body===b[j].body);});
ck("all public types retained",Object.entries(I.full_inventory.full_public_types).every(([k,v])=>I.old_peer.full_public_types[k]===v&&I.source.includes(v)&&I.audit.includes(v)));
ck("full1",I.full_inventory.endpoints.length===1&&(I.audit.match(/^example/gm)||[]).length===1);
ck("original failure exact",I.original_review.checks_failed===0&&I.original_review.partition.failed.includes(I.full_inventory.module)&&!I.original_review.partition.accepted.includes(I.full_inventory.module));
ck("no native promotion",d.runtime_effect==="UNMEASURED");ck("paired readbacks",I.source_readbacks.length===2&&I.source_readbacks.every(x=>x.exact));
ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
ck("preserved goal",!d.after.includes("at _hback _hout ⊢")&&d.after.includes("by first | rfl | omega"));
const bad=checks.filter(x=>!x.pass);return{schema:"p196-two-four-tactic-repair-author-check-v1",status:bad.length?"BLOCKED":"STATIC_SOURCE_PASS_NATIVE_PENDING",source_pair:d.current_pair,checks,checks_passed:checks.length-bad.length,checks_failed:bad.length,blockers:bad,full_types:1,explicit_callers:13,native_acceptance:false,scalar_reexecutions:0,original196_status:"UNDECIDED"};}
