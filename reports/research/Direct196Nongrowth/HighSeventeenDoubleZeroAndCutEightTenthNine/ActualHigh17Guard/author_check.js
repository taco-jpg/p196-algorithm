function review(I){
const B=I.build,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,prop,spine,compact,project,trimComments};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),checks=[],findings=[];
function ck(n,v){if(!v)throw Error("CHECK_FAILED "+n);checks.push({name:n,pass:true});}
function eq(n,a,b){ck(n,a===b);}function same(n,a,b){eq(n,P.compact(a),P.compact(b));}
function lay(d){let n=P.prop(d.result);if(n.kind==="forall")n=n.body;let e=n.right;while(e.kind==="arrow")e=e.right;ck("SAME outer exists",e.kind==="exists");const fs=P.spine(e.body);let st=fs.at(-1);while(st.kind==="arrow")st=st.right;ck("SAME stop exists",st.kind==="exists");const sf=P.spine(st.body);return{whole:n,exists:e,fields:fs,stop:st,stopFields:sf,pal:sf.at(-1)};}
for(const[k,v]of Object.entries(I.outputs))for(const f of ["bytes","sha256","git_blob"])eq(k+" "+f,pin(v.raw)[f],v.pin[f]);
for(const[k,v]of [["parent",B.parent.source],["parent audit",B.parent.audit],["canonical7",B.supplier.source],["canonical audit",B.supplier.audit],["Foundation",B.foundation]])for(const f of ["bytes","sha256","git_blob"])eq(k+" "+f,pin(v.raw)[f],v.pin[f]);
const s=I.outputs.source.raw,a=I.outputs.audit.raw,d=P.decl(s,"theorem "+B.endpoint),pd=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),ad=P.decl(a,"example"),pad=P.decl(B.parent.audit.raw,"example");
eq("arity24",d.names.length,24);eq("caller names",JSON.stringify(d.names),JSON.stringify(pd.names));eq("full domain",d.domain,pd.domain);
eq("whole header inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal),pd.header);
const fq=B.module+"."+B.endpoint,ofq=B.parent.module+"."+B.parent.endpoint;
eq("whole expanded audit inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(fq).join(ofq).replace(B.auditNewPal,B.auditOldPal),B.parent.audit.raw);
const L=lay(d),PL=lay(pd),AL=lay(ad),PAL=lay(pad);
for(const[tag,x,y]of [["source",L,PL],["audit",AL,PAL]]){eq(tag+" witness binders",x.exists.binders,y.exists.binders);eq(tag+" SAME stop",x.stop.binders,y.stop.binders);eq(tag+" outer fields",x.fields.length,y.fields.length);eq(tag+" stop fields",x.stopFields.length,y.stopFields.length);for(let i=0;i<x.fields.length-1;i++)eq(tag+" unchanged outer"+i,x.fields[i].raw,y.fields[i].raw);for(let i=0;i<x.stopFields.length-1;i++)eq(tag+" unchanged stop"+i,x.stopFields[i].raw,y.stopFields[i].raw);same(tag+" whole retained Pal result",x.pal.right.left.raw,y.pal.right.raw);same(tag+" Pal guard",x.pal.left.raw,y.pal.left.raw);same(tag+" exact additive result",x.pal.right.right.raw,B.extra);}
const old=P.project(PL.pal.right,B.old_high17_projection);eq("old17 projection kind",old.kind,"arrow");same("old17 guard",old.left.raw,"columnSum f U 7=17");same("old zero consequence",P.spine(old.right)[0].raw,"columnSum f U 8=0");
const core=P.spine(PL.stopFields[0])[0];same("retained cut lower bound",P.spine(core)[0].raw,"7≤matchedStop");same("retained F prefix",PL.stopFields[3].raw,"[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");same("nine interval",PL.stopFields[4].raw,"∀ i,6≤i→i<matchedStop→columnSum f U i=9");same("strict F room",PL.stopFields[5].raw,"2*matchedStop<U");
const sd=P.decl(B.supplier.source.raw,"theorem "+B.supplier.endpoint);eq("canonical arity7",sd.names.length,7);
let sp=P.prop(sd.result);for(const g of ["Palindrome (orbit 196 (t+7))","columnSum f W 7=17","columnSum f W 8=0"]){eq("canonical guard kind",sp.kind,"arrow");same("canonical guard "+g,sp.left.raw,g);sp=sp.right;}
const subst=sp.raw.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>B.aliases[t]||t);
const added=P.prop(B.extra);same("only added branch guard",added.left.raw,"columnSum f U 7=17");same("complete canonical result alpha-renamed",added.right.raw,subst);
const fn=P.spine(sp);eq("all15 canonical fields retained",fn.length,15);
for(const[n,v]of Object.entries(B.aliases)){if(n!=="W")ck("fresh local name "+v,!d.names.includes(v)&&!PL.exists.binders.split(/\s+/).includes(v));}
eq("same current F-width substitution",B.aliases.W,"U");
for(const x of ["have hWhole := hCut hPal","refine ⟨hWhole,?_⟩","intro hSeventeen","have hNineFrame := hWhole.1.1.1.2 hSeventeen","have hF8Zero : columnSum f U 8=0 := hNineFrame.1","have hStopMin : 7≤matchedStop := hRich.1.1","have ht : 3≤t := by omega","have hF6Nine : columnSum f U 6=9 := hNine 6 (by omega) (by omega)"])ck("actual proof "+x,d.body.includes(x));
ck("same24 parent call",d.body.includes(B.parent.module.replace("P196.Direct196Nongrowth.","")+"."+B.parent.endpoint+"\n      "+d.names.join(" ")));
ck("numeric width public supplier",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t"));ck("canonical same-current width",d.body.includes("canonical_columns_agree\n      (orbit 196 t) d z L Z hd hz"));
for(let i=0;i<6;i++)ck("literal prefix projection"+i,d.body.includes("congrArg (fun xs : List Nat => xs["+i+"]!) hPrefixSix"));
ck("canonical seven exact call",d.body.includes("exact HighSeventeenZeroActualGuard.actual_high_seventeen_zero_guard_profiles\n    t U f ht hf (by omega) hPrefixSeven hPal hSeventeen hF8Zero"));
eq("whole generated proof",d.body,B.proof.trim());
const meta=JSON.parse(I.outputs.metadata.raw),ledger=JSON.parse(I.outputs.ledger.raw);eq("metadata arity24",meta.endpoints[0].arity,24);eq("metadata complete type",meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result);eq("metadata expanded audit",meta.endpoints[0].expanded_audit_type,ad.result);
eq("canonical slots7",ledger.canonical7_map.length,7);eq("conclusion slots3",ledger.conclusion_arguments.length,3);
eq("preserved settings",s.slice(s.indexOf("set_option autoImplicit"),s.indexOf("namespace "+B.module)).trim(),B.settings);
for(const b of [/\bsorry\b/,/\badmit\b/,/\baxiom\s+/,/\bnative_decide\b/,/\bby_contra\b/,/set_option\s+maxHeartbeats\s+0/])ck("no shortcut "+b,!b.test(P.trimComments(s)));
eq("source only",meta.status,"SOURCE_ONLY_UNCOMPILED");eq("canonical reviewed579",B.supplier.independent.checks,579);eq("canonical findings20",B.supplier.independent.findings,20);eq("parent stays peer pending",B.parent.status,"AUTHOR_FROZEN_PEER_PENDING");
for(const k of ["builder","input"])ck("genuine "+k+" before checks",I.receipts[k].created&&I.receipts[k].whole_readback);
findings.push(
"All24 original callers and whole current2863 result remain literal.",
"SAME eight canonical witnesses and matchedStop are retained.",
"Old F9=7→F10=18 and high17 M7=3 results remain within the parent.",
"F8=0 comes from the old high17 conclusion, not a new caller.",
"Exact retained cut>=7 and strict F-room derive9<=U.",
"Current canonical width bound derives3<=t internally.",
"Retained prefix6 and the same nine interval yield the canonical7 prefix.",
"Complete canonical7 result is copied with fresh local let names.",
"All15 fields, including three nongrowth clocks and seven-step identity, remain.",
"S7=14 and S8=4/5/6 keep correlated D/U/R reflected9 bits011/100/101.",
"No selected-run premise, arbitrary tail, extra guard or new witness.",
"Canonical7 independent579+20 is reused without repeating its proof.",
"New parent2863 remains independently pending; no admission is promoted.",
"Code and complete input saved before two author runs; no native/host/ref.");
return{schema:"p196-actual-seventeen-future-guard-author-review-v1",status:"PASS_SOURCE_AUTHOR_CHECKS_NATIVE_PENDING",counts:{checks:checks.length,findings:findings.length},checks,findings,pins:Object.fromEntries(Object.entries(I.outputs).map(([k,v])=>[k,v.pin])),reused_authorities:{supplier:B.supplier.independent,older_actual:B.reused_full_source_review,parent_status:B.parent.status},native:0};
}
return review;