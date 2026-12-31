"use strict";
function verify(F,H,S,G){
 const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const api=JSON.parse(F.api),inv=JSON.parse(F.inverse),rd=S.scan(F.raw),ad=S.scan(F.actual),pd=S.scan(F.parent_actual);
 for(const [name,id]of Object.entries(F.identities)){const x=H.ident(F[name]);test("identity:"+name,x.bytes===id.bytes&&x.sha256===id.sha256&&x.git_blob===id.git_blob,x);}
 const pub=[...rd,...ad].filter(d=>!d.private);
 test("new6/57/3",pub.length===6&&pub.reduce((n,d)=>n+d.arity,0)===57&&pub.filter(d=>d.kind==="def").length===3);
 test("full211/1626/114",api.inventory.full.queries===211&&api.inventory.full.arguments===1626&&api.inventory.full.bodies===114);
 const mods=["P196.Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts","P196.Direct196Nongrowth.TwoEntryActualTenEightResidualPorts"];
 test("raw exact audit",G.audit([mods[0]],rd.filter(d=>!d.private))===F.raw_audit);
 test("Actual exact audit",G.audit([mods[1]],ad.filter(d=>!d.private))===F.actual_audit);
 test("public exact audit",G.audit(mods,pub)===F.public_audit);
 for(const d of pub){const m=api.public.find(x=>x.qualified===d.qualified);
 test("full declaration:"+d.name,m?.declaration===d.declaration);
 test("complete header:"+d.name,m?.header===d.header);
 test("ordered arguments:"+d.name,JSON.stringify(m?.args)===JSON.stringify(d.args));
 test("axiom request:"+d.name,F.public_audit.includes("#print axioms "+d.qualified));
 if(d.kind==="def")test("complete body:"+d.name,F.public_audit.includes("("+d.body+") := by\n  exact Iff.rfl"));
 }
 for(const d of api.private_helpers)test("private declaration:"+d.name,rd.find(x=>x.name===d.name)?.declaration===d.declaration);
 const donor={d693:S.scan(F.helper_donor),corrected:S.scan(F.corrected17)};
 for(const d of inv.literal_helpers){const list=d.owner==="d69310daf476c952e87fba3d1a15b2b35293538a"?donor.d693:donor.corrected;
 test("literal helper:"+d.name,list.find(x=>x.name===d.name)?.declaration===d.before&&d.before===d.after&&rd.find(x=>x.name===d.name)?.declaration===d.after);}
 const old=pd.find(d=>d.name==="retain_same_ten_eight_seventeen"),now=ad.find(d=>d.name==="retain_same_ten_eight_residual");
 test("original9 binders",old.binders===now.binders&&now.arity===9);
 for(const d of inv.parent_definitions)test("whole parent predicate:"+d.parent,d.new.slice(d.offset,d.offset+d.old.length)===d.old&&pd.find(x=>x.name===d.parent)?.body===d.old&&ad.find(x=>x.name===d.selected)?.body===d.new);
 test("parent phase first",ad.find(d=>d.name==="TenEightResidualPhaseAt").body.startsWith("TenEightSeventeenPhaseAt t W P w d p g ∧"));
 test("parent result first",ad.find(d=>d.name==="ActualTenEightResidualHistory").body.startsWith("ActualTenEightSeventeenHistory t P d p g ∧"));
 test("parent endpoint once",(F.actual.match(/have parent := retain_same_ten_eight_seventeen t P d p g ht old fourth start/g)||[]).length===1);
 const roles={source:"raw",actual:"actual",raw_audit:"raw_audit",actual_audit:"actual_audit",public_audit:"public_audit"};
 for(const x of inv.added_files){test("addition:"+x.role,x.before===""&&x.after===F[roles[x.role]]);test("added identity:"+x.role,H.ident(x.after).git_blob===x.after_identity.git_blob);}
 let a=F.parent_audit;for(const s of [...inv.audit.spans].sort((x,y)=>y.at-x.at)){test("forward audit span:"+s.at,a.slice(s.at,s.at+s.before.length)===s.before);a=a.slice(0,s.at)+s.after+a.slice(s.at+s.before.length);}
 test("whole forward audit",a===F.full_audit);
 const pre=inv.audit.spans[0].after,post=inv.audit.spans[1].after;
 test("whole inverse audit",F.full_audit.startsWith(pre)&&F.full_audit.endsWith(post)&&F.full_audit.slice(pre.length,-post.length)===F.parent_audit);
 test("211 full queries",(F.full_audit.match(/^#print axioms /gm)||[]).length===211);
 test("211 full examples",(F.full_audit.match(/^example\b/gm)||[]).length===211);
 test("114 body checks by exact inherited111 plus new3",api.inventory.inherited.bodies===111&&(G.section(pub).match(/exact Iff\.rfl/g)||[]).length===3);
 const corrected=S.scan(F.corrected17),orig=S.scan(F.original17);
 for(const d of orig.filter(d=>!d.private)){const n=corrected.find(x=>x.name===d.name);test("corrected parent public:"+d.name,n?.header===d.header&&(d.kind!=="def"||n.body===d.body));}
 test("corrected parent selected",api.inherited.selected_raw===H.ident(F.corrected17).git_blob);
 for(const [name,s]of [["raw",F.raw],["actual",F.actual]]){test("no admitted proof:"+name,!/\b(sorry|admit|native_decide)\b/.test(s));test("no new axiom:"+name,!/^axiom\s/m.test(s));test("explicit binders:"+name,s.includes("set_option autoImplicit false"));test("default limits:"+name,!/set_option\s+(maxHeartbeats|maxRecDepth)/.test(s));}
 test("ground tactics guarded",!/(?:rw|simp only) \[[^\n]*\]\n\s+decide\b/.test(F.raw));
 for(const [label,needle]of [
 ["old high fifth","eight_entry_accepted_high_fifth L W P"],["old complete u15","eight_entry_fifteen_open L W P"],
 ["actual eighth room","actual_growing_cell L a 8 aa endA (by omega) room"],
 ["actual r8 reflection","actual_back W r 8 ar"],["actual u8 reflection","actual_back W u 8 au"],["actual p7 reflection","actual_back P p 7 ap"],
 ["full SourceGuard transport","nine_band_step P g 6 ag endG guard"],
 ["complete band","nine_coupled_at P h p g 7 coupled"],["complete low exit","low_exit_coupled P h p g 7 coupled"],
 ["true q7 map","rw [mapQ 7 (by omega)] at gc7"],["true h7 map","rw [mapH 7 (by omega)] at hc7"],["true p7 map","rw [mapP 7 (by omega)] at pc7"],
 ["old supplied exit","eight_entry_existing_exit L W P"],["all input records","⟨retainedSystem, retainedJoin, retainedIncoming, ?_⟩"],
 ["explicit case guards","(fifteen : u 5 = 15) (eight : q 6 = 8)"],
 ["derived sixth alternatives","a 6 = 12 ∧ carry a 7 = 1 ∧ carry a (L - 6) = 1"],
 ["conditional beta restriction","have thirteen : r 7 = 13 →"],
 ["low k4 retained","(k = 4 ∧ (q 7 = 7 ∨ q 7 = 8))"],
 ["later alternatives retained","(5 ≤ k ∧ (q 7 = 1 ∨ q 7 = 6 ∨ q 7 = 9 ∨ q 7 = 10))"],
 ["variable correlated low output","g 7 = 2 * carry h (P - 8) + carry p (P - 8)"]
 ])test("source scope:"+label,F.raw.includes(needle));
 for(const [label,needle]of [
 ["same guards","columnSum w W 4 = 8 → columnSum u U 5 = 15"],["same q6","columnSum w W 6 = 8"],
 ["same existing system","have system := (eight q8).1"],["same existing B","have incoming := (accepted q8).1"],
 ["same genuine q bit","rw [zero] at joinedZero"],["same supplied B argument","(columnSum b K) system joinedZero incoming u15 q68"],
 ["whole old refinement retained","beforeC, accepted, seventeen, refined"],
 ["old clock","Canonical (orbit 196 (t - 9)) a L"],
 ["all old return data","TenBoundaryData L W P"],["same old actual endpoint","ht old fourth start"]
 ])test("actual binding:"+label,F.actual.includes(needle));
 test("no u15 exclusion",!F.raw.includes("u 5 ≠ 15")&&!F.actual.includes("columnSum u U 5 ≠ 15"));
 test("no q6-eight exclusion",!F.raw.includes("q 6 ≠ 8"));
 test("rejected helper absent",!F.raw.includes("flat_double_inlet_upper"));
 return {schema:"p196.q4-eight-u15-q68.text-data-checks.v1",status:checks.every(x=>x.pass)?"PASS_TEXT_DATA_ONLY":"FAILED",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,Lean:0,host:0,provider:0,math_status:"Source inspection is separate from these executed text/data comparisons."};
}
return {verify};
