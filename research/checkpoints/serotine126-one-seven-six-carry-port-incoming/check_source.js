(function checkSource(I,H) {
const checks=[];
const check=(name,ok,detail)=>checks.push({name,pass:Boolean(ok),detail:detail===undefined?null:detail});
const eq=(name,a,b)=>check(name,a===b,{actual:a,expected:b});
const c=I.candidate,s=c.source,a=c.audit;
const decls=Array.from(s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm)).map((m,i,ms)=>{
 let end=i+1<ms.length?ms[i+1].index:s.indexOf("#print axioms",m.index);
 if(end<0)end=s.length;
 return {private:Boolean(m[1]),name:m[3],text:s.slice(m.index,end).trimEnd()};
});
eq("source complete byte pin",JSON.stringify(H.pin(s)),JSON.stringify(c.source_pin));
eq("audit complete byte pin",JSON.stringify(H.pin(a)),JSON.stringify(c.audit_pin));
eq("only Foundation direct import",JSON.stringify(Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1])),JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
eq("audit sole current module import",JSON.stringify(Array.from(a.matchAll(/^import (.+)$/gm),m=>m[1])),JSON.stringify([c.module]));
eq("one source namespace",Array.from(s.matchAll(/^namespace /gm)).length,1);
eq("one source namespace end",Array.from(s.matchAll(/^end /gm)).length,1);
eq("one public theorem",JSON.stringify(decls.filter(x=>!x.private).map(x=>x.name)),JSON.stringify([c.name]));
eq("eleven private declarations",decls.filter(x=>x.private).length,11);
eq("eight literal donor declarations",I.donors.length,8);
for(const d of I.donors){
 const origin=I.donor_sources[d.origin],found=decls.filter(x=>x.name===d.name);
 eq("unique donor "+d.name,found.length,1);
 eq("whole donor declaration "+d.name,found[0]&&found[0].text,d.text);
 eq("donor source occurrence "+d.name,origin.content.split(d.text).length-1,1);
}
for(const [name,v] of Object.entries(I.donor_sources)){
 eq("complete donor source pin "+name,JSON.stringify(H.pin(v.content)),JSON.stringify(v.pin));
 eq("actual Git API donor blob "+name,v.api_git_blob,v.pin.git_blob_sha1);
}
const sourceCommand="#print axioms "+c.fqn;
eq("ordered source axiom command",JSON.stringify(Array.from(s.matchAll(/^#print axioms .+$/gm),m=>m[0])),JSON.stringify([sourceCommand]));
eq("ordered audit axiom command",JSON.stringify(Array.from(a.matchAll(/^#print axioms .+$/gm),m=>m[0])),JSON.stringify([sourceCommand]));
check("source axiom print inside namespace",s.indexOf(sourceCommand)<s.indexOf("\nend "+c.module));
eq("one literal full audit example",Array.from(a.matchAll(/^example\b/gm)).length,1);
const ss=s.indexOf("theorem "+c.name)+("theorem "+c.name).length;
const as=a.indexOf("example")+7;
const rawS=s.slice(ss,s.indexOf(":=",ss));
const rawA=a.slice(as,a.indexOf(":=",as));
eq("literal complete source type",rawS,c.raw_public_type);
eq("literal complete audit type",rawA,c.raw_audit_type);
eq("raw source audit byte equality",rawS,rawA);
eq("trimmed source audit byte equality",rawS.trim(),rawA.trim());
eq("all eleven actual audit callers",c.args.join(" "),"k W d hk hcanon hW h0 h1 h2 hlow hhigh");
eq("audit exact full FQN application",a.split("exact "+c.fqn+" "+c.args.join(" ")).length-1,1);
check("source caller retains current low cuts",rawS.includes("(hlow : [carry (columnSum d W) 0")&&rawS.includes("= [0, 0, 0, 0])"));
check("source caller retains current reflected cuts",rawS.includes("(hhigh : [carry (columnSum d W) W")&&rawS.includes("= [0, 0, 0, 1])"));
check("positive-time SAME original196 canonical caller",rawS.includes("(hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W)"));
check("width-seven caller and width-eight conclusion",rawS.includes("(hW : 7 ≤ W)")&&rawS.includes("8 ≤ W ∧"));
check("SAME earlier canonical row and width",rawS.includes("Canonical (orbit 196 (k-1)) r L")&&rawS.includes("7 ≤ L")&&rawS.includes("L+1 = W"));
check("complete actual column join retained",rawS.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i)"));
check("actual carry bit bounds and correlations",rawS.includes("b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧ c ≤ b ∧ c ≤ h"));
check("exact incoming prefix",rawS.includes("[10, 6+9*b, 9*c]"));
check("exact incoming low cuts",rawS.includes("= [0, 1, b, c]"));
check("exact incoming reflected cuts",rawS.includes("= [1, b, c, h]"));
check("nongrowth excluded by literal accepted helper",c.publicBlock.includes("exact nongrowing_impossible (columnSum r L) L ha hng hout0"));
check("width-seven symmetry cut tied to SAME predecessor",c.publicBlock.includes("have hsym := ha.2.2.2.1 2")&&c.publicBlock.includes("have hcutIndex : L-3 = 3"));
check("current fourth carry uses supplied current low cut",c.publicBlock.includes("[hcurrent3, hlow3, Nat.reduceAdd, Nat.reduceDiv]"));
check("current reflected cut identifies the same fourth carry",c.publicBlock.includes("have hcurrentIndex : W-3 = 4")&&c.publicBlock.includes("using hhigh3"));
check("new scalar conjunction built before goal simplification",c.scalars.includes("refine ⟨?_, ?_, ?_, ?_⟩ <;>")&&!c.scalars.includes("at hback hout ⊢"));
check("no new width substitution",!c.publicBlock.includes("subst "));
check("no proof holes or native decision tactics",!(/\b(sorry|admit|axiom|native_decide)\b/.test(s)));
check("no external evaluation command",!/^#(eval|run|exec)/m.test(s));
for(const [name,n] of Object.entries(I.operations))eq("operation zero "+name,n,0);
eq("own exact allocation comment",I.ownership.comment_id,8067752510);
check("own allocation full readback exact",I.ownership.exact_readback===true);
for(const [role,record] of Object.entries(I.accepted_donor_intakes)){
 eq("complete saved intake text pin "+role,JSON.stringify(H.pin(record.content)),JSON.stringify(record.pin));
 eq("actual saved intake API blob "+role,record.api_git_blob,record.pin.git_blob_sha1);
 const j=JSON.parse(record.content);
 eq("saved intake blockers "+role,j.checks_failed,0);
 const suffix=role==="accepted_outer"?".OuterOneThreeColumnImage":".NineFourteenTenTwoIncomingProfile";
 const matches=j.modules.filter(m=>m.module.endsWith(suffix));
 eq("one selected accepted donor module "+role,matches.length,1);
 const m=matches[0],p=I.donor_sources[role].pin;
 eq("accepted original source bytes "+role,m.source.bytes,p.bytes);
 eq("accepted original source SHA256 "+role,m.source.sha256,p.sha256);
 eq("accepted original source Git blob "+role,m.source.git_blob,p.git_blob_sha1);
 eq("three accepted original stage receipts "+role,m.stage_receipts.length,3);
 eq("saved original trace remains null "+role,m.trace,null);
 eq("saved original canonical replay key remains null "+role,m.canonical_replay_key,null);
}
const D=I.compatibility,P=D.patches[0];
eq("compatibility original source pin",JSON.stringify(H.pin(D.before_source)),JSON.stringify(D.before_pin));
eq("compatibility current source pin",JSON.stringify(H.pin(D.after_source)),JSON.stringify(D.after_pin));
eq("compatibility original replacement occurs once",D.before_source.split(P.from).length-1,1);
eq("compatibility whole source forward",D.before_source.replace(P.from,P.to),s);
eq("compatibility whole source inverse",s.replace(P.to,P.from),D.before_source);
const oldStart=D.before_source.indexOf("theorem "+c.name)+("theorem "+c.name).length;
eq("compatibility full public type unchanged",D.before_source.slice(oldStart,D.before_source.indexOf(":=",oldStart)),rawS);
eq("compatibility full audit pin unchanged",JSON.stringify(H.pin(a)),JSON.stringify(D.audit_pin));
check("compatibility explicit core contradiction used",c.publicBlock.includes("apply Decidable.byContradiction\n    intro hnot")&&!c.publicBlock.includes("by_contra "));
eq("compatibility exact byte delta",H.pin(s).bytes-H.pin(D.before_source).bytes,32);
return {schema:"p196-source-author-static-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"AUTHOR_STATIC_FAILURE",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,new_scalar_census_executed:false,source_pin:H.pin(s),audit_pin:H.pin(a)};
})
