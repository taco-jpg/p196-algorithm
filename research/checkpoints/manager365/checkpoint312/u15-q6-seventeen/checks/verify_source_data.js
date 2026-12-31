"use strict";
function verify(F,H,S,G){
 const checks=[];const test=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const api=JSON.parse(F.api),inv=JSON.parse(F.inverse),rd=S.scan(F.raw),ad=S.scan(F.actual),pd=S.scan(F.parent_actual);
 for(const [name,id]of Object.entries(F.identities)){const got=H.ident(F[name]);test("identity:"+name,got.bytes===id.bytes&&got.sha256===id.sha256&&got.git_blob===id.git_blob,got);}
 const pub=[...rd,...ad].filter(d=>!d.private);
 test("public inventory",pub.length===6&&pub.reduce((n,d)=>n+d.arity,0)===57&&pub.filter(d=>d.kind==="def").length===3);
 test("full inventory",api.inventory.full.queries===205&&api.inventory.full.arguments===1569&&api.inventory.full.bodies===111);
 test("literal public audit",G.audit(["P196.Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts","P196.Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts"],pub)===F.public_audit);
 for(const d of pub){const m=api.public.find(x=>x.qualified===d.qualified);test("full declaration:"+d.name,m?.declaration===d.declaration);test("complete header:"+d.name,m?.header===d.header);test("ordered arguments:"+d.name,JSON.stringify(m?.args)===JSON.stringify(d.args));test("axiom request:"+d.name,F.public_audit.includes("#print axioms "+d.qualified));if(d.kind==="def")test("complete definition:"+d.name,F.public_audit.includes("("+d.body+") := by\n  exact Iff.rfl"));}
 const old=pd.find(d=>d.name==="retain_same_ten_eight_accepted"),now=ad.find(d=>d.name==="retain_same_ten_eight_seventeen");
 test("original nine binders",old.binders===now.binders&&now.arity===9);
 for(const pair of inv.parent_definitions){test("whole parent body:"+pair.parent,pair.new.slice(pair.offset,pair.offset+pair.old.length)===pair.old);}
 test("parent actual result first",ad.find(d=>d.name==="ActualTenEightSeventeenHistory").body.startsWith("ActualTenEightAcceptedHistory t P d p g ∧"));
 test("parent phase first",ad.find(d=>d.name==="TenEightSeventeenPhaseAt").body.startsWith("TenEightAcceptedPhaseAt t W P w d p g ∧"));
 test("parent endpoint once",(F.actual.match(/have parent := retain_same_ten_eight_accepted t P d p g ht old fourth start/g)||[]).length===1);
 for(const d of api.private_helpers){const own=rd.find(x=>x.name===d.name);test("private body:"+d.name,own?.declaration===d.declaration);if(d.exact_donor)test("literal helper donor:"+d.name,S.scan(F.helper_donor).find(x=>x.name===d.name)?.declaration===d.declaration);}
 let f=F.parent_audit;for(const [i,s]of inv.audit.spans.entries()){test("forward span:"+i,f.slice(s.offset,s.offset+s.before.length)===s.before);f=f.slice(0,s.offset)+s.after+f.slice(s.offset+s.before.length);}test("full forward audit",f===F.full_audit);
 let b=F.full_audit;for(const [i,s]of [...inv.audit.spans].reverse().entries()){test("inverse span:"+i,b.slice(s.offset,s.offset+s.after.length)===s.after);b=b.slice(0,s.offset)+s.before+b.slice(s.offset+s.after.length);}test("full inverse audit",b===F.parent_audit);
 test("full205 requests",(F.full_audit.match(/^#print axioms /gm)||[]).length===205);
 test("full205 examples",(F.full_audit.match(/^example/gm)||[]).length===205);
 for(const [name,s]of [["raw",F.raw],["actual",F.actual]]){test("no admitted proof:"+name,!/\b(sorry|admit|native_decide)\b/.test(s));test("no new axiom:"+name,!/^axiom\s/m.test(s));test("explicit binders:"+name,s.includes("set_option autoImplicit false"));test("no limit escalation:"+name,!/set_option\s+(maxHeartbeats|maxRecDepth)/.test(s));}
 for(const [label,needle]of [
 ["derived high seed port","eight_entry_accepted_high_fifth L W P"],
 ["full retained fifteen","eight_entry_fifteen_open L W P"],
 ["all true eighth-source room","actual_growing_cell L a 8 aa endA (by omega) room"],
 ["actual r8 reflected recurrence","actual_back W r 8 ar"],
 ["actual u8 reflected recurrence","actual_back W u 8 au"],
 ["actual v8 reflected recurrence","actual_back W v 8 av"],
 ["actual h7 reflected recurrence","actual_back P h 7 ah"],
 ["whole guard transport","nine_band_step P g 6 ag endG guard"],
 ["complete coupled state","nine_coupled_at P h p g 7 coupled"],
 ["old supplied first exit","eight_entry_existing_exit L W P"],
 ["retained complete input","⟨retainedSystem, retainedJoin, retainedIncoming, ?_⟩"],
 ["explicit u15 guard","(fifteen : u 5 = 15) (seventeen : q 6 = 17)"],
 ["r8 genuine zero","have rb8 : carry r (W - 8) = 0"],
 ["q7 eighteen","have q718 : q 7 = 18"],
 ["h7 seventeen","have h717 : h 7 = 17"],
 ["g7 full nine","have g79 : g 7 = 9 := band7.1"],
 ["conditional exit offset","have four : k = 4 := by omega"]
 ])test("source port:"+label,F.raw.includes(needle));
 for(const [label,needle]of[
 ["all explicit original branches","columnSum w W 4 = 8 → columnSum u U 5 = 15"],
 ["same q6","columnSum w W 6 = 17"],
 ["same existing incoming","have incoming := (accepted q8).1"],
 ["same existing system","have system := (eight q8).1"],
 ["same genuine q bit","rw [zero] at joinedZero"],
 ["same existing B","(columnSum b K) system joinedZero incoming u15 q617"],
 ["preserved B/C records","b, K, beforeB, c, H, beforeC, accepted, refined"]
 ])test("actual binding:"+label,F.actual.includes(needle));
 test("no u15 exclusion",!F.raw.includes("u 5 ≠ 15")&&!F.actual.includes("columnSum u U 5 ≠ 15"));
 test("no q6-eight elimination",!F.raw.includes("q 6 ≠ 8"));
 test("no old false helper",!F.raw.includes("flat_double_inlet_upper"));
 return {schema:"p196.q4-eight-u15-q617.text-data-checks.v1",status:checks.every(x=>x.pass)?"PASS_TEXT_DATA_ONLY":"FAILED",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,Lean:0,host:0,provider:0,independent_math_review:"Separate; these executed comparisons do not certify proof elaboration."};
}
return {verify};
