
function checkIncoming(input, resolved, H) {
 const out=[];const check=(name,ok)=>out.push({name,pass:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const decl=Function(input.helpers.decl+";return decl;")();
 const f=Function(input.helpers.parser+";return {balanced,binderArgs,scanLean};")();
 const A=Function("decl",input.helpers.parser+";"+input.helpers.api+";return apiDecl;")(decl);
 const trim=d=>d.split("\n\n/--")[0].trim();
 for(const [key,v]of Object.entries(input.records)){
  const body=resolved[v.git_blob];
  check("whole-identity:"+key,!!body&&eq(H.ident(body),v));
  if(key.toLowerCase().includes("audit"))check("balanced:"+key,f.balanced(body));
 }
 const raw=resolved[input.records.raw.git_blob],actual=resolved[input.records.actual.git_blob];
 const audit=resolved[input.records.publicAudit.git_blob],full=resolved[input.records.fullAudit.git_blob];
 for(const e of input.public){
  const s=e.owner.git_blob===input.records.raw.git_blob?raw:actual;
  const fresh=A(s,e.name,e.owner);
  check("header:"+e.name,fresh.header===e.header);
  check("all-binders:"+e.name,eq(fresh.args,e.args)&&f.binderArgs(e.binders).length===e.arity);
  check("query:"+e.name,full.includes("#print axioms "+e.qualified));
  check("header-balanced:"+e.name,f.balanced(e.header));
  if(e.kind==="theorem"){
   check("full-type:"+e.name,audit.includes(e.header.replace(new RegExp("^theorem\\s+"+e.name+"\\b"),"example")+" := by"));
   check("all-argument-call:"+e.name,audit.includes("exact "+e.qualified+" "+e.args.join(" ")));
  }else{
   check("whole-body:"+e.name,audit.includes("("+e.body+") := by\n  exact Iff.rfl"));
   check("body-balanced:"+e.name,f.balanced(e.body));
  }
 }
 for(const e of input.extra){
  const s=resolved[e.owner.git_blob];check("extra-owner:"+e.name,!!s&&s.slice(e.offset,e.offset+e.declaration.length)===e.declaration);
  check("extra-full-example:"+e.name,full.includes(e.body_check));
  check("extra-query:"+e.name,full.includes(e.audit_query));
  check("extra-all-binders:"+e.name,eq(f.binderArgs(e.binders),e.args));
  check("extra-balanced:"+e.name,f.balanced(e.body_check));
 }
 const donor=resolved[input.donor.identity.git_blob];
 for(const h of input.donor.helpers){
  check("private-donor:"+h.name,trim(decl(raw,h.name))===h.body&&trim(decl(donor,h.name))===h.body);
 }
 const parent=resolved[input.records.parentActual.git_blob];
 const old=A(parent,"retain_same_ten_history",input.records.parentActual);
 const now=input.public.find(e=>e.name==="retain_same_ten_incoming_history");
 check("original-nine-binders",old.binders===now.binders&&eq(old.args,now.args)&&now.arity===9);
 check("whole-parent-result-first",now.type.startsWith("ActualTenNextHistory t P d p g ∧"));
 check("same-w-universal-conclusion",now.type.includes("∀ (w : Nat → Nat) (W : Nat),\n        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g"));
 const oldAt=A(parent,"TenHistoryAt",input.records.parentActual);
 const newAt=input.public.find(e=>e.name==="TenIncomingHistoryAt");
 check("whole-parent-at-first",newAt.body.startsWith("TenHistoryAt t W P w d p g ∧\n  "));
 check("whole-old-body-literal",newAt.body.includes(oldAt.body));
 const ports=input.public.find(e=>e.name==="EarlierTenPorts");
 const rawThm=input.public.find(e=>e.name==="same_3097_incoming_correlation");
 check("full-raw-output-bound-in-Actual",ports.body===rawThm.type);
 check("two-genuine-predecessor-calls",(actual.match(/Direct196Overflow.ZeroGapASecondActual\.previous_columns/g)||[]).length===2);
 check("clock-first-call",actual.includes("previous_columns (t - 7) U u (by omega) hu"));
 check("clock-second-call",actual.includes("previous_columns (t - 8) M r (by omega) hr"));
 check("clock-r-normalized",actual.includes("t - 7 - 1 = t - 8"));
 check("clock-a-normalized",actual.includes("t - 8 - 1 = t - 9"));
 check("derived-room",actual.includes("have hU6 : 6 ≤ U := by")&&actual.includes("have index : U - 1 - 0 = 4 := by omega"));
 check("actual-original-bit",actual.includes("have joined : EarlierTenPorts L M U (carry (columnSum w W) 5)"));
 check("same-u-map",actual.includes("widthA mapA widthR mapR hU6 u0 u1 u2 u3 branch"));
 check("accepted-claim-removed",!raw.includes("accepted one/ten"));
 check("one-ten-public-use-once",(raw.match(/have earlier := one_ten_image_source_lower/g)||[]).length===1);
 check("one-ten-complete-argument-order",raw.includes("one_ten_image_source_lower a r L M ha widthA mapA (by omega) r0 r1"));
 check("both-modes-considered",raw.includes("by_cases ng : carry r M = 0")&&raw.includes("by_contra notNG"));
 check("growing-r-exclusion-has-true-map",raw.includes("growing_three_zero_impossible M r u hr (by omega) growing maps u0 u1"));
 check("derived-r-third-lower",raw.includes("r2lower")&&raw.includes("rcases cell_nine (r 2)"));
 check("joint-forward-reflected-cut",rawThm.type.includes("carry r 6 = b ∧ carry r (M - 5) = b"));
 check("joint-exact-balance",rawThm.type.includes("u 5 + 20 * b = 2 * r 5 + carry r (M - 6)"));
 check("both-survivors",rawThm.type.includes("7 ≤ r 5 ∧ r 5 ≤ 9")&&rawThm.type.includes("10 ≤ r 5 ∧ r 5 ≤ 12"));
 check("no-source-placeholder",![raw,actual].some(s=>/\b(?:sorry|admit)\b|^\s*axiom\b/m.test(f.scanLean(s))));
 check("new5-51",input.public.length===5&&input.public.reduce((n,e)=>n+e.arity,0)===51);
 check("extra3-18",input.extra.length===3&&input.extra.reduce((n,e)=>n+e.arity,0)===18);
 check("full61-examples",(full.match(/^example\b/gm)||[]).length===61);
 const qs=[...full.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("full61-unique-queries",qs.length===61&&new Set(qs).size===61);
 const combine=Function(input.combine+";return combine;")();
 check("unchanged-parent53-full-composition",combine(resolved[input.records.parentAudit.git_blob],audit,resolved[input.records.extraAudit.git_blob])===full);
 const c=input.commentCorrection,oldRaw=resolved[c.old.git_blob];
 check("comment-forward",oldRaw.slice(0,c.offset)+c.after+oldRaw.slice(c.offset+c.before.length)===raw);
 check("comment-reverse",raw.slice(0,c.offset)+c.before+raw.slice(c.offset+c.after.length)===oldRaw);
 check("comment-stripped-source-unchanged",f.scanLean(oldRaw)===f.scanLean(raw));
 return {status:out.every(x=>x.pass)?"PASS_DATA_SOURCE_API_ONLY_UNCOMPILED":"CHECK_FAILURE",total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),checks:out,native_runs:0,finite_sweeps:0};
}

