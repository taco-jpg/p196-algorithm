function reviewFiveNineUpperSource(I,U){
 const S=I.source,A=I.audit,M=I.module,checks=[],C=(name,p)=>checks.push({name,pass:p===true});
 const names=["actual196_five_nine_seven_incoming_profile","actual196_five_nine_eight_incoming_profile"];
 const pubs=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[1],type:S.slice(m.index+m[0].length,S.indexOf(":=",m.index+m[0].length))}));
 const aud=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+m[0].length,A.indexOf(":=",m.index+m[0].length)));
 C("two exact public declarations",JSON.stringify(pubs.map(x=>x.name))===JSON.stringify(names));
 C("twenty total declarations",[...S.matchAll(/^(?:private )?(?:def|theorem) /gm)].length===20);
 C("foundation only",JSON.stringify([...S.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 C("audit only imports candidate",JSON.stringify([...A.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify([M]));
 C("no prohibited proof holes or evaluation",!/\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(S.replace(/^#print axioms .*$/gm,"")));
 C("literal complete public and imported types",pubs.length===aud.length&&pubs.every((p,i)=>p.type===aud[i]));
 for(let i=0;i<2;i++){
  C("nine callers "+names[i],A.includes(M+"."+names[i]+" k W d hk hcanon hW h0 h1 h2"));
  C("same actual predecessor "+names[i],pubs[i].type.includes("Canonical (orbit 196 (k-1)) r L"));
  C("all-column join "+names[i],pubs[i].type.includes("(∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i)"));
  C("both alternatives "+names[i],pubs[i].type.includes("carry (columnSum r L) L = 0")&&pubs[i].type.includes("carry (columnSum r L) L = 1"));
 }
 C("twelve donor declarations",I.donors.length===12);
 for(const d of I.donors)C("literal reused donor "+d.name,S.includes(d.source+"\n\n"));
 for(const [label,t]of[["source",S],["audit",A]])C(label+" exact axiom queries",JSON.stringify([...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(names.map(n=>M+"."+n)));
 C("tail7 width bound",pubs[0].type.includes("6 ≤ W ∧")&&pubs[0].type.includes("(L = 5 → b = 1 ∧ h = a)"));
 C("tail8 distinct low widths",pubs[1].type.includes("(L = 5 → a = 0)")&&pubs[1].type.includes("(L = 4 → a = b ∧ h = 1)")&&pubs[1].type.includes("(L = 5 → b = 0 ∧ h = a)"));
 return {schema:"p196-five-nine-upper-author-source-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_types:pubs.map(p=>({name:M+"."+p.name,raw_bytes:U.utf8encode(p.type).length,trim_bytes:U.utf8encode(p.type.trim()).length,raw_type:p.type})),native_actions:0,original_actions:0};
}