function checkWidthFiveClosure(I,U){
"use strict";const checks=[],C=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const extract=(src,name)=>{const re=new RegExp("^(?:private )?(?:def|theorem|structure) "+name+"\\b[\\s\\S]*?(?=^(?:private )?(?:def|theorem|structure) |^end )","m");return src.match(re)?.[0]??null;};
const balance=s=>{const stack=[],p={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(c in p&&stack.pop()!==p[c])return false;}return !stack.length;};
const imports=s=>(s.match(/^import .+$/gm)||[]).map(s=>s.slice(7));
C("complete source pin",eq(U.pin(I.source),I.source_pin));C("complete audit pin",eq(U.pin(I.audit),I.audit_pin));
C("source exact two imports",eq(imports(I.source),["P196.Foundations.LychrelDigitSums",I.public_provider.module]));C("sole audit import",eq(imports(I.audit),[I.module]));
C("two public declarations",(I.source.match(/^theorem /gm)||[]).length===2);C("ten private declarations",(I.source.match(/^private (?:def|theorem) /gm)||[]).length===10);
C("two audit examples",(I.audit.match(/^example\b/gm)||[]).length===2);
for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){C("source option "+s,I.source.includes("set_option "+s+"\n"));C("audit option "+s,I.audit.includes("set_option "+s+"\n"));}
C("source namespace",I.source.includes("namespace "+I.module+"\n")&&I.source.endsWith("end "+I.module+"\n"));
C("source delimiters",balance(I.source));C("audit delimiters",balance(I.audit));
C("no admitted or unsafe declarations",!/^\s*(?:sorry|admit|axiom|opaque|unsafe)\b/m.test(I.source));
C("no evaluator or process runner",!/(#eval|run_cmd|IO\.Process|native_decide)/.test(I.source));
const examples=[...I.audit.matchAll(/^example\b/gm)];
const publicBlocks=I.endpoints.map(n=>extract(I.source,n));
for(let i=0;i<I.endpoints.length;i++){
const n=I.endpoints[i],p=publicBlocks[i],raw=p.slice(("theorem "+n).length,p.indexOf(":=")),a=I.audit.slice(examples[i].index+7,I.audit.indexOf(":=",examples[i].index));
C(n+" raw type exact",raw===I.raw_types[i]&&raw===a);C(n+" trim type exact",raw.trim()===a.trim());C(n+" balanced type",balance(raw));
C(n+" raw byte count",U.pin(raw).bytes===[207,266][i]);C(n+" trim byte count",U.pin(raw.trim()).bytes===[201,260][i]);
const names=[...raw.matchAll(/\(([^():]+?)\s*:\s*/g)].flatMap(m=>m[1].trim().split(/\s+/));
C(n+" exact caller names",eq(names,I.caller_names[i])&&names.length===[9,13][i]);
C(n+" source axiom command",I.source.includes("#print axioms "+n+"\n"));
C(n+" audit axiom command",I.audit.includes("#print axioms "+I.module+"."+n+"\n"));
C(n+" audit full direct application",I.audit.includes(I.module+"."+n+"\n    "+I.caller_names[i].join(" ")));
}
C("whole source assembly",I.assembly.header+I.assembly.donors.map(d=>d.text).join("")+I.assembly.publics.join("")+I.assembly.footer===I.source);
C("ten donor inventory",I.assembly.donors.length===10);
for(let i=0;i<I.donor_sources.length;i++){
const d=I.donor_sources[i],A=JSON.parse(d.acceptance_text),r=A.accepted.find(x=>x.module===d.module);
C("accepted donor "+i+" source pin",eq(U.pin(d.text),d.pin));
C("accepted donor "+i+" saved receipt pin",eq(U.pin(d.acceptance_text),d.acceptance_pin));
C("accepted donor "+i+" exact source acceptance",r&&r.source_sha256===d.pin.sha256&&r.source_bytes===d.pin.bytes);
C("accepted donor "+i+" three saved PASS stages",r&&r.stage_receipts.length===3&&r.stage_receipts.every(s=>s.status==="PASS"));
}
for(const d of I.assembly.donors){const origin=d.name==="ng_zero_zero"?I.donor_sources[1]:I.donor_sources[0];C("literal donor "+d.name,extract(origin.text,d.name)===d.text&&extract(I.source,d.name)===d.text);}
C("two donor NgCell definitions identical",extract(I.donor_sources[0].text,"NgCell")===extract(I.donor_sources[1].text,"NgCell"));
const P=I.public_provider,providerBlock=extract(P.text,P.endpoint),providerRaw=providerBlock.slice(("theorem "+P.endpoint).length,providerBlock.indexOf(":="));
C("public provider full source pin",eq(U.pin(P.text),P.pin));C("public provider full audit pin",eq(U.pin(P.audit),P.audit_pin));C("public provider complete raw API",providerRaw===P.raw_type&&U.pin(providerRaw).bytes===2371);
C("provider type audit equality",P.audit.slice(P.audit.indexOf("\nexample")+8,P.audit.indexOf(":=",P.audit.indexOf("\nexample")))===P.raw_type);
C("provider remains native pending",P.native_accepted===false&&P.independent_review_pending===true);
const p0=publicBlocks[0],p1=publicBlocks[1],r0=I.raw_types[0],r1=I.raw_types[1];
C("standalone positive time",r0.includes("(hk : 0 < k)"));C("standalone exact width five",r0.includes("(hW : W = 5)"));
for(const s of ["columnSum d W 0 = 2","columnSum d W 1 = 18","columnSum d W 2 = 18"])C("standalone premise "+s,r0.includes(s));
C("standalone conclusion False",r0.trim().endsWith(": False"));
C("same actual predecessor selection once",(p0.match(/actual_predecessor k W d hk hcanon/g)||[]).length===1);
C("three complete emitted column joins",[0,1,2].every(i=>p0.includes("(hcols "+i+" (by omega)).trans h"+i)));
C("NG exact width retained",p0.includes("have hLW : L = W")&&p0.includes("simpa only [nextWidth,if_pos hng] using hwidth"));
C("accepted generic scalar three direct calls",(p0.match(/:= ng_zero_zero _ /g)||[]).length===3);
C("head output two call",p0.includes(":= ng_zero_zero _ 2 _ _"));C("two output eighteen calls",(p0.match(/:= ng_zero_zero _ 18 _ _/g)||[]).length===2);
C("typed depth-one cut",p0.includes("change carry (columnSum r L) 1 = 0 at hl1"));
C("typed reflected depth-one cut",p0.includes("change carry (columnSum r L) (L-1) = 0 at hh1"));
C("typed depth-two cut",p0.includes("change carry (columnSum r L) 2 = 0 at hl2"));
C("typed reflected depth-two cut",p0.includes("change carry (columnSum r L) (L-2) = 0 at hh2"));
C("typed odd center",p0.includes("change columnSum r L 2 = 9 at hp2"));
C("same canonical center parity",p0.includes("ha.2.2.2.2 2 (by omega) (by omega)")&&p0.includes("rw [hp2] at heven"));
C("growing second bound direct call",p0.includes("growing_small_second_bound (columnSum r L) L 2")&&p0.includes("rw [ht1] at hsecond"));
C("strong original clock two",r1.includes("(hk2 : 2 ≤ k)"));C("original width-four caller retained",r1.includes("(hW : 4 ≤ W)"));C("both bit callers retained",r1.includes("(hbb : b ≤ 1) (hcb : c ≤ 1)"));
C("original affine premise retained",r1.includes("columnSum d W 1 = 13+4*b")&&r1.includes("columnSum d W 2 = 3+10*b+5*c"));C("width-six-only conclusion",r1.trim().endsWith(": 6 ≤ W"));
C("public provider called once",(p1.match(/FiveThirteenThreeAffineIncomingProfile\.actual196_five_thirteen_three_affine_incoming_profile/g)||[]).length===1);
C("all provider callers forwarded",p1.includes("k W b c d (by omega) hcanon hW hbb hcb h0 h1 h2"));
C("same predecessor width five",p1.includes("have hLfive : L = 5 := hLW.trans hfive"));C("provider width-five selector applied",p1.includes("obtain ⟨hb1,hc1⟩ := hfiveR hLfive"));
C("prefix equalities extracted exactly",(p1.match(/List\.cons\.inj/g)||[]).length===3);
C("same predecessor clock application",p1.includes("(k-1) L r (by omega) hcanonR hLfive hp0 hp1n hp2n"));
C("growing width branch retained",p1.includes("rcases hgBranch with ⟨_hg,hLW,_hb0,_hc1,_hcases⟩"));
C("no public width substitution",!publicBlocks.some(p=>/^\s*subst\b/m.test(p)));
C("zero new scalar diagnostics",I.status.scalar_diagnostics_executed===0);C("source-only verification",I.status.lean_executed===false&&I.status.accepted_proofs_executed===false&&I.status.independent_review===false&&I.status.native_acceptance===false);
C("no native original binary intake ref operation",["native_actions","original_endpoint_actions","binary_reads","production_intake_invocations","ref_mutations"].every(k=>I.status[k]===0));
const failed=checks.filter(c=>!c.pass);return{schema:"p196-r126-five-thirteen-width-five-closure-author-static-v1",status:failed.length?"AUTHOR_STATIC_CHECKS_FAIL":"AUTHOR_STATIC_CHECKS_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,failed_checks:failed,lean_executed:false,scalar_diagnostics_executed:0,accepted_proofs_executed:false};
}