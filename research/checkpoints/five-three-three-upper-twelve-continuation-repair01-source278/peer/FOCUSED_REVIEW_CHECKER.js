function review278Repair01(I,H,R){
 const checks=[],c=(id,ok)=>checks.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const k of Object.keys(I))c("identity."+k,eq(H.fingerprint(I[k].raw),I[k].pin));
 const s=I.source.raw,o=I.previous.raw,a=I.audit.raw,d=I.delta.doc,edits=d.edits;
 c("delta.exact_six",edits.length===6);
 c("delta.previous",eq(d.preimage,I.previous.pin));c("delta.current",eq(d.current,I.source.pin));c("delta.audit",eq(d.unchanged_full_literal_audit,I.audit.pin));
 let f=o;
 for(const e of edits){c("forward.unique."+e.id,f.split(e.before).length-1===1);f=f.replace(e.before,e.after);}
 c("forward.whole",f===s);
 let inv=s;
 for(const e of [...edits].reverse()){c("inverse.unique."+e.id,inv.split(e.after).length-1===1);inv=inv.replace(e.after,e.before);}
 c("inverse.whole",inv===o);
 const names=t=>[...t.matchAll(/^(?:private\s+)?(?:theorem|def)\s+(\w+)/gm)].map(m=>({name:m[1],at:m.index}));
 const ds=names(o),ns=names(s),changed=new Set(edits.map(e=>e.declaration));
 c("declarations36",ds.length===36&&eq(ds.map(x=>x.name),ns.map(x=>x.name))&&changed.size===6);
 for(let i=0;i<ds.length;i++){
  const x=ds[i],y=ns[i];
  c("header."+x.name,R.declaration(o,x.name).header===R.declaration(s,x.name).header);
  if(!changed.has(x.name))c("whole_other."+x.name,o.slice(x.at,ds[i+1]?.at??o.length)===s.slice(y.at,ns[i+1]?.at??s.length));
 }
 for(const e of edits.slice(0,5)){
  c("fallback.only."+e.id,e.before.replace(/<;> omega\n$/,"<;> first | omega | decide\n")===e.after);
  const body=R.declaration(s,e.declaration).body;
  c("fallback.numeral_before_decide."+e.id,body.includes("with rfl | rfl")&&body.includes("cases ")&&body.endsWith("first | omega | decide"));
  const oldGroup=I.prior_scalar.doc.groups.find(g=>g.helper===e.declaration);
  c("retained.scalar_statement."+e.id,!!oldGroup&&eq(oldGroup.header,H.fingerprint(R.declaration(s,e.declaration).header)));
 }
 const pub="same_selected_five_three_three_upper_twelve_continuation";
 const p=R.declaration(s,pub),p0=R.declaration(o,pub),audit=R.declaration(a,"literal_"+pub);
 const alias=edits[5];
 c("alias.exact_old_span",alias.before==="    · have clash : 12+1=2 := by simpa only [uTwelve] using lower.2\n      exact False.elim (twelve_not_lower_two clash)\n");
 c("alias.exact_new_span",alias.after==="    · have emission : U k+1=2 := lower.2\n      have clash : 12+1=2 := by simpa only [uTwelve] using emission\n      exact False.elim (twelve_not_lower_two clash)\n");
 c("alias.public_only",p0.body.replace(alias.before.trim(),alias.after.trim())===p.body);
 c("alias.local_k_retained",p.body.includes("let k := j+1"));
 c("alias.actual_same_phase",p.body.includes("same_matched_ancestor_phase_step P U W j 2"));
 c("public22",p.groups.length===22);c("literal22",audit.groups.length===22);
 c("prefix_exact",s.slice(0,ns[0].at)===o.slice(0,ds[0].at));
 const qs=t=>t.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 c("source_queries2_exact",qs(s).length===2&&eq(qs(s),qs(o)));c("audit_queries2",qs(a).length===2);
 c("no_trust_shortcut",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(R.strip(s)));
 const errors=I.failure_log.raw.split("\n").filter(l=>l.includes(": error:")),counts={};
 for(const x of errors){const m=/\.lean:(\d+):\d+: error:/.exec(x);if(m)counts[m[1]]=(counts[m[1]]||0)+1;}
 c("failure24655",I.failure_log.pin.bytes===24655&&eq(I.failure_log.pin,d.actual_failure.original_log));
 c("failure_all67",errors.length===67&&eq(counts,{"134":8,"156":2,"175":6,"219":48,"241":2,"523":1}));
 c("failure66_omega",errors.filter(l=>l.includes("omega could not prove")).length===66);
 c("failure_alias_actual",I.failure_log.raw.includes("U (j + 1) + 1 = 2 : Prop")&&I.failure_log.raw.includes("12 + 1 = 2 : Prop"));
 c("failure_fixed_tuple",d.actual_failure.run_id===52766601845&&d.actual_failure.job_id===163320467397&&d.actual_failure.head==="f3f9d7641c8ac9edcc2372ad89983c605e6f3339");
 c("retained_original_peer",eq(I.prior_review.doc.source,I.previous.pin)&&eq(I.prior_review.doc.full_literal_audit,I.audit.pin));
 c("retained_counts",I.prior_review.doc.counts.current_comparisons===188&&I.prior_review.doc.counts.independent_closed_scalar_cases===320&&I.prior_review.doc.counts.assessments===18);
 return{schema:"p196-source278repair01-focused-independent-comparisons-v1",source:I.source.pin,previous:I.previous.pin,audit:I.audit.pin,delta:I.delta.pin,raw_failure_log:I.failure_log.pin,comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,records:checks,execution:{current_focused:1,old_source_suite:0,old_scalar_suite:0,author_suite:0,lean:0,native:0,provider:0,ref:0}};
}