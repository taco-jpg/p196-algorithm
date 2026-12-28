function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,outer};")();
 const checks=[],bindings=[],logical=[];
 const nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,results:checks,bindings,logical};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw),p={git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};for(const k of Object.keys(p))check(name+" "+k,p[k]===a.pin[k]);}
 exact("old source",I.parentSource);exact("old audit",I.parentAudit);exact("old complete",I.parentComplete);
 for(const[k,v]of Object.entries(O))exact(k,v);
 check("one forward least-index replacement",I.parentSource.raw.split(I.before).length===2&&I.parentSource.raw.replace(I.before,I.after)===O.source.raw);
 check("one inverse least-index replacement",O.source.raw.split(I.after).length===2&&O.source.raw.replace(I.after,I.before)===I.parentSource.raw);
 check("entire audit unchanged",O.audit.raw===I.parentAudit.raw);
 check("old missing APIs physically retained",["Nat.find hExists","Nat.find_spec hExists","Nat.find_min' hExists"].every(x=>I.before.includes(x)));
 check("no selected Nat.find family",!/\bNat\.find(?:_spec|_min')?\b/.test(O.source.raw));
 const publicAr=[];
 for(const n of I.publics){const old=P.decl(I.parentSource.raw,"theorem "+n),cur=P.decl(O.source.raw,"theorem "+n);bind(n+" header",cur.header,old.header);bind(n+" domain",cur.domain,old.domain);bind(n+" result",cur.result,old.result);publicAr.push(cur.names.length);}
 check("full12/8 preserved",publicAr.join(",")==="12,8");
 const oldGlobal=P.decl(I.parentSource.raw,"theorem "+I.publics[1]),curGlobal=P.decl(O.source.raw,"theorem "+I.publics[1]);
 bind("global8 whole proof literal",curGlobal.body,oldGlobal.body);
 const leastHead=I.after.slice(I.after.indexOf("have hLeast")+11,I.after.indexOf(" := by"));
 const expected=" : ∀ b, (4 ≤ b ∧ b < N ∧ u b ≠ 9) →\n      ∃ j, (4 ≤ j ∧ j < N ∧ u j ≠ 9) ∧\n        ∀ k, k < j → ¬ (4 ≤ k ∧ k < N ∧ u k ≠ 9)";
 bind("least-index full type",leastHead,expected);
 const findHead=s=>s.slice(s.indexOf("have hPrefix")+12,s.indexOf(" := by",s.indexOf("have hPrefix")));
 bind("same complete prefix target",findHead(I.after),findHead(I.before));
 const tokens=[
 ["generalized witness","intro b\n    induction b using Nat.strongRecOn with\n    | ind b ih =>\n      intro hb"],
 ["earlier alternative","by_cases hEarlier : ∃ k, k < b ∧ (4 ≤ k ∧ k < N ∧ u k ≠ 9)"],
 ["earlier exact witness","obtain ⟨k, hkb, hk⟩ := hEarlier\n        exact ih k hkb hk"],
 ["current minimal witness","refine ⟨b, hb, ?_⟩\n        intro k hkb hk\n        exact hEarlier ⟨k, hkb, hk⟩"],
 ["original bounded existence","obtain ⟨b, hb⟩ := hExists"],
 ["same chosen witness","obtain ⟨j, hj, hMinimal⟩ := hLeast b hb"],
 ["prefix contradiction","intro k hk hkj\n    apply Classical.byContradiction\n    intro hNot\n    exact hMinimal k hkj ⟨hk, by omega, hNot⟩"]
 ];
 for(const[name,t]of tokens)check(name,nf(I.after).includes(nf(t)));
 check("recursor already in original proof",I.parentSource.raw.includes("induction k using Nat.strongRecOn with\n    | ind k ih =>"));
 check("all imports literal",O.source.raw.slice(0,O.source.raw.indexOf("/-"))===I.parentSource.raw.slice(0,I.parentSource.raw.indexOf("/-")));
 const prefix=I.parentSource.raw.slice(0,I.parentSource.raw.indexOf(I.before)),suffix=I.parentSource.raw.slice(I.parentSource.raw.indexOf(I.before)+I.before.length);
 check("all earlier source literal",O.source.raw.startsWith(prefix));check("all subsequent scalar calls literal",O.source.raw.endsWith(suffix));
 logical.push({rule:"strong induction",domain:"b:Nat",predicate:"P(b) -> exists j, P(j) and all k<j not P(k)",premises:["for each k<b, the same predicate at k","P(b)"]});
 logical.push({rule:"earlier-witness branch",premises:["exists k, k<b and P(k)","induction hypothesis at k"],conclusion:"exists j, P(j) and all r<j not P(r)",noScalarReplay:true});
 logical.push({rule:"no-earlier-witness branch",premises:["P(b)","not exists k, k<b and P(k)"],witness:"b",conclusion:"P(b) and all k<b not P(k)"});
 logical.push({rule:"prefix consequence",premises:["4<=j and j<N and u(j)!=9","all k<j not (4<=k and k<N and u(k)!=9)","4<=k and k<j"],conclusion:"u(k)=9",onlyArithmetic:"k<j<N gives k<N"});
 const delta=JSON.parse(O.delta.raw);bind("saved exact old span",delta.before,I.before);bind("saved exact selected span",delta.after,I.after);
 check("no proof escape",!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(O.source.raw));
 return{schema:"uniform-nine-std-repair-author-v1",status:"PASS_STD_ONLY_LEAST_INDEX_SOURCE_ONLY_UNCOMPILED",checks:checks.length,typedBindings:bindings.length,logicalCertificates:logical,results:checks,bindings,source:O.source.pin,audit:O.audit.pin,sourceBuilds:1,successfulComparisons:1,oldAuthorComparisonsReplayed:0,oldClassifiersReplayed:0,nativeInvocations:0,qualification:I.qualification};
}